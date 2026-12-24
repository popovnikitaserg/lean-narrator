import Lean
import Lean.Elab.Frontend
import Lean.Elab.InfoTree
import Lean.Meta

open Lean Elab


structure ExportNodeFrame where
  nodeId : Nat
  parentNodeId : Option Nat
  parentTacticId : Option Nat
  rootTacticId : Option Nat
  siblingIndex : Nat
  tacticRecordIndex : Option Nat := none
  deriving Inhabited

def optionNatJson : Option Nat → Json
  | some value => toJson value
  | none => Json.null


def positionJson (ctx : ContextInfo) (pos : String.Pos.Raw) : Json :=
  let p := ctx.fileMap.toPosition pos
  Json.mkObj [("line", p.line), ("column", p.column)]

def syntaxRangeJson (ctx : ContextInfo) (stx : Syntax) : Json :=
  match stx.getPos? with
  | none => Json.null
  | some startPos =>
      let endPos := stx.getTailPos?.getD startPos
      Json.mkObj [
        ("start", positionJson ctx startPos),
        ("end", positionJson ctx endPos),
      ]

def syntaxText (ctx : ContextInfo) (stx : Syntax) : IO String := do
  let fmt ← ctx.runMetaM {} (ctx.ppSyntax {} stx)
  let text := fmt.pretty
  if text.startsWith "failed to pretty print" then
    return stx.prettyPrint.pretty
  return text

def syntaxSourceText (ctx : ContextInfo) (stx : Syntax) : String :=
  match stx.getPos?, stx.getTailPos? with
  | some startPos, some endPos => String.Pos.Raw.extract ctx.fileMap.source startPos endPos
  | _, _ => ""

def isIdentLikeSource (stx : Syntax) (source : String) : Bool :=
  stx.isIdent ||
  (source.length > 1 && source.all fun c =>
    c.isAlphanum || c == '_' || c == '.' || c == '\'' || c == '«' || c == '»')

def syntaxIdentText (ctx : ContextInfo) (stx : Syntax) : String :=
  let source := (syntaxSourceText ctx stx).trimAscii.toString
  if source.isEmpty then stx.prettyPrint.pretty else source

def exprText (ctx : ContextInfo) (lctx : LocalContext) (mctx : MetavarContext) (expr : Expr) : IO String := do
  let fmt ← ctx.runMetaM lctx (Lean.Meta.withMCtx mctx (Lean.Meta.ppExpr expr))
  return fmt.pretty

def rawExpr (expr : Expr) : String :=
  s!"{repr expr}"

def rawExprId (projectId declName kind : String) (expr : Expr) : String :=
  s!"expr:{projectId}:{declName}:{kind}:{hash (rawExpr expr)}"

def rawExprIdFromText (projectId declName kind raw : String) : String :=
  s!"expr:{projectId}:{declName}:{kind}:{hash raw}"

def rawExprJsonOnce (seen : IO.Ref (Std.HashMap String Bool)) (id raw : String) : IO Json := do
  let emitted ← seen.get
  if emitted.contains id then
    pure Json.null
  else
    seen.set (emitted.insert id true)
    pure (Json.str raw)

structure FragmentHole where
  mvarId : MVarId
  kind : String
  inGoalsAfter : Bool
  deriving Inhabited

partial def instantiateFragment (mctx : MetavarContext) (goalsAfter : Array MVarId)
    (e : Expr) (seen : Array MVarId := #[]) : Expr × Array FragmentHole :=
  match e with
  | .mvar mvarId =>
      if seen.contains mvarId then
        (e, #[])
      else
        match mctx.findDecl? mvarId with
        | none =>
            (e, #[{ mvarId := mvarId, kind := "unknown", inGoalsAfter := goalsAfter.contains mvarId }])
        | some decl =>
            if decl.kind.isSyntheticOpaque then
              (e, #[{ mvarId := mvarId, kind := "opaque", inGoalsAfter := goalsAfter.contains mvarId }])
            else
              match mctx.getExprAssignmentCore? mvarId with
              | some assigned =>
                  instantiateFragment mctx goalsAfter assigned (seen.push mvarId)
              | none =>
                  let kind :=
                    if mctx.getDelayedMVarAssignmentCore? mvarId |>.isSome then "delayed" else "unassigned"
                  (e, #[{ mvarId := mvarId, kind := kind, inGoalsAfter := goalsAfter.contains mvarId }])
  | .app fn arg =>
      let (fn', h1) := instantiateFragment mctx goalsAfter fn seen
      let (arg', h2) := instantiateFragment mctx goalsAfter arg seen
      (mkApp fn' arg', h1 ++ h2)
  | .lam name type body bi =>
      let (type', h1) := instantiateFragment mctx goalsAfter type seen
      let (body', h2) := instantiateFragment mctx goalsAfter body seen
      (Expr.lam name type' body' bi, h1 ++ h2)
  | .forallE name type body bi =>
      let (type', h1) := instantiateFragment mctx goalsAfter type seen
      let (body', h2) := instantiateFragment mctx goalsAfter body seen
      (Expr.forallE name type' body' bi, h1 ++ h2)
  | .letE name type value body nondep =>
      let (type', h1) := instantiateFragment mctx goalsAfter type seen
      let (value', h2) := instantiateFragment mctx goalsAfter value seen
      let (body', h3) := instantiateFragment mctx goalsAfter body seen
      (Expr.letE name type' value' body' nondep, h1 ++ h2 ++ h3)
  | .mdata data value =>
      let (value', holes) := instantiateFragment mctx goalsAfter value seen
      (Expr.mdata data value', holes)
  | .proj name index value =>
      let (value', holes) := instantiateFragment mctx goalsAfter value seen
      (Expr.proj name index value', holes)
  | _ => (e, #[])

partial def exprNodeCount (e : Expr) : Nat :=
  match e with
  | .app fn arg => exprNodeCount fn + exprNodeCount arg + 1
  | .lam _ type body _ => exprNodeCount type + exprNodeCount body + 1
  | .forallE _ type body _ => exprNodeCount type + exprNodeCount body + 1
  | .letE _ type value body _ => exprNodeCount type + exprNodeCount value + exprNodeCount body + 1
  | .mdata _ value => exprNodeCount value + 1
  | .proj _ _ value => exprNodeCount value + 1
  | _ => 1

partial def collectUsage (e : Expr) (position : String := "value") :
    Array (FVarId × String) × Array (Name × String) :=
  match e with
  | .fvar fvarId => (#[(fvarId, position)], #[])
  | .const name _ => (#[], #[(name, position)])
  | .app fn arg =>
      let (fv1, c1) := collectUsage fn "applied_head"
      let (fv2, c2) := collectUsage arg "argument"
      (fv1 ++ fv2, c1 ++ c2)
  | .lam _ type body _ =>
      let (fv1, c1) := collectUsage type "type_level"
      let (fv2, c2) := collectUsage body "value"
      (fv1 ++ fv2, c1 ++ c2)
  | .forallE _ type body _ =>
      let (fv1, c1) := collectUsage type "type_level"
      let (fv2, c2) := collectUsage body "type_level"
      (fv1 ++ fv2, c1 ++ c2)
  | .letE _ type value body _ =>
      let (fv1, c1) := collectUsage type "type_level"
      let (fv2, c2) := collectUsage value "argument"
      let (fv3, c3) := collectUsage body "value"
      (fv1 ++ fv2 ++ fv3, c1 ++ c2 ++ c3)
  | .mdata _ value => collectUsage value position
  | .proj _ _ value => collectUsage value "argument"
  | _ => (#[], #[])

def fvarOccurrenceMap (occs : Array (FVarId × String)) :
    Array (FVarId × Array String) :=
  let grouped := occs.foldl (init := ({} : Std.HashMap String (FVarId × Array String)))
    fun map (fvarId, kind) =>
      let key := fvarId.name.toString
      match map.get? key with
      | some (id, kinds) =>
          if kinds.contains kind then map else map.insert key (id, kinds.push kind)
      | none => map.insert key (fvarId, #[kind])
  grouped.toArray.map (fun (_, value) => value)
    |>.qsort (fun a b => a.1.name.toString < b.1.name.toString)

def constOccurrenceMap (occs : Array (Name × String)) :
    Array (Name × Array String) :=
  let grouped := occs.foldl (init := ({} : Std.HashMap String (Name × Array String)))
    fun map (name, kind) =>
      let key := name.toString
      match map.get? key with
      | some (n, kinds) =>
          if kinds.contains kind then map else map.insert key (n, kinds.push kind)
      | none => map.insert key (name, #[kind])
  grouped.toArray.map (fun (_, value) => value)
    |>.qsort (fun a b => a.1.toString < b.1.toString)

def primaryUsageKind (kinds : Array String) : String :=
  if kinds.contains "applied_head" then "applied_head"
  else if kinds.contains "argument" then "argument"
  else if kinds.contains "value" then "value"
  else "type_level"

def localDeclType (localDecl : LocalDecl) : Expr :=
  match localDecl with
  | .cdecl _ _ _ type _ _ => type
  | .ldecl _ _ _ type _ _ _ => type

def localDeclUserName (localDecl : LocalDecl) : Name :=
  match localDecl with
  | .cdecl _ _ userName _ _ _ => userName
  | .ldecl _ _ userName _ _ _ _ => userName

def localDeclIsLet (localDecl : LocalDecl) : Bool :=
  match localDecl with
  | .ldecl .. => true
  | .cdecl .. => false

def fvarIsProp (ctx : ContextInfo) (lctx : LocalContext) (fvarId : FVarId) : IO Bool := do
  match lctx.find? fvarId with
  | none => pure false
  | some localDecl =>
      try
        ctx.runMetaM lctx (Lean.Meta.isProp (localDeclType localDecl))
      catch _ => pure false


partial def collectExprSymbols (expr : Expr) (fvars : Array FVarId := #[])
    (consts : Array Name := #[]) : Array FVarId × Array Name :=
  match expr with
  | .fvar fvarId =>
      (if fvars.contains fvarId then fvars else fvars.push fvarId, consts)
  | .const name _ =>
      (fvars, if consts.contains name then consts else consts.push name)
  | .app fn arg =>
      let (fvars, consts) := collectExprSymbols fn fvars consts
      collectExprSymbols arg fvars consts
  | .lam _ type body _ =>
      let (fvars, consts) := collectExprSymbols type fvars consts
      collectExprSymbols body fvars consts
  | .forallE _ type body _ =>
      let (fvars, consts) := collectExprSymbols type fvars consts
      collectExprSymbols body fvars consts
  | .letE _ type value body _ =>
      let (fvars, consts) := collectExprSymbols type fvars consts
      let (fvars, consts) := collectExprSymbols value fvars consts
      collectExprSymbols body fvars consts
  | .mdata _ value => collectExprSymbols value fvars consts
  | .proj _ _ value => collectExprSymbols value fvars consts
  | _ => (fvars, consts)

def localDeclJson (ctx : ContextInfo) (projectId declName : String)
    (mctx : MetavarContext) (lctx : LocalContext)
    (seenRawExprs : IO.Ref (Std.HashMap String Bool))
    (localDecl : LocalDecl) (isBinderOfDecl : Bool := false) : IO Json := do
  let (fvarId, userName, type, value?) :=
    match localDecl with
    | .cdecl _ fvarId userName type _ _ => (fvarId, userName, type, none)
    | .ldecl _ fvarId userName type value _ _ => (fvarId, userName, type, some value)
  let prop ← fvarIsProp ctx lctx fvarId
  let typePretty ← exprText ctx lctx mctx type
  let typeExprRaw := rawExpr type
  let typeExprId := rawExprIdFromText projectId declName "local-type" typeExprRaw
  let typeExprRawJson ← rawExprJsonOnce seenRawExprs typeExprId typeExprRaw
  let valuePretty ← match value? with
    | some value => do
        let pretty ← exprText ctx lctx mctx value
        pure (Json.str pretty)
    | none => pure Json.null
  pure <| Json.mkObj [
    ("fvar_id", fvarId.name.toString),
    ("user_name", userName.toString),
    ("inaccessible_name", Json.bool (userName.isAnonymous || userName.toString.contains '✝')),
    ("type_pretty", typePretty),
    ("type_expr_id", typeExprId),
    ("type_expr_raw", typeExprRawJson),
    ("is_prop", Json.bool prop),
    ("is_let", Json.bool value?.isSome),
    ("is_binder_of_decl", Json.bool isBinderOfDecl),
    ("value_pretty", valuePretty),
  ]

def goalStateJson (ctx : ContextInfo) (projectId declName : String)
    (mctx : MetavarContext) (seenRawExprs : IO.Ref (Std.HashMap String Bool))
    (mvarId : MVarId) (markBinders : Bool := false) : IO Json := do
  match mctx.findDecl? mvarId with
  | none =>
      pure <| Json.mkObj [
        ("mvar_id", mvarId.name.toString),
        ("target_pretty", Json.null),
        ("target_expr_id", Json.null),
        ("target_expr_raw", Json.null),
        ("locals", Json.arr #[]),
      ]
  | some decl =>
      let targetPretty ← exprText ctx decl.lctx mctx decl.type
      let targetExprRaw := rawExpr decl.type
      let targetExprId := rawExprIdFromText projectId declName "goal-type" targetExprRaw
      let targetExprRawJson ← rawExprJsonOnce seenRawExprs targetExprId targetExprRaw
      let mut locals : Array Json := #[]
      for fvarId in decl.lctx.getFVarIds do
        if let some localDecl := decl.lctx.find? fvarId then
          locals := locals.push
            (← localDeclJson ctx projectId declName mctx decl.lctx seenRawExprs localDecl markBinders)
      pure <| Json.mkObj [
        ("mvar_id", mvarId.name.toString),
        ("target_pretty", targetPretty),
        ("target_expr_id", targetExprId),
        ("target_expr_raw", targetExprRawJson),
        ("locals", Json.arr locals),
      ]

def usedFVarJson (ctx : ContextInfo) (lctx : LocalContext) (fvarId : FVarId) : IO Json := do
  match lctx.find? fvarId with
  | none =>
      pure <| Json.mkObj [("fvar_id", fvarId.name.toString)]
  | some localDecl =>
      let userName := localDeclUserName localDecl
      let prop ← fvarIsProp ctx lctx fvarId
      pure <| Json.mkObj [
        ("fvar_id", fvarId.name.toString),
        ("user_name", userName.toString),
        ("inaccessible_name", Json.bool (userName.isAnonymous || userName.toString.contains '✝')),
        ("is_prop", Json.bool prop),
        ("is_let", Json.bool (localDeclIsLet localDecl)),
        ("occurrence_kinds", Json.arr #[]),
      ]

def aggregateFVarJson (ctx : ContextInfo) (lctx : LocalContext)
    (occs : Array (FVarId × String)) : IO (Array Json) := do
  let mut result : Array Json := #[]
  for (fvarId, kinds) in fvarOccurrenceMap occs do
    let mut payload ← usedFVarJson ctx lctx fvarId
    let kindsJson := Json.arr (kinds.qsort (· < ·) |>.map Json.str)
    payload := payload.setObjVal! "occurrence_kinds" kindsJson
    result := result.push payload
  return result

def aggregateConstJson (occs : Array (Name × String)) : Array Json :=
  constOccurrenceMap occs |>.map fun (name, kinds) =>
    Json.mkObj [
      ("name", name.toString),
      ("usage_kind", primaryUsageKind kinds),
      ("usage_kinds", Json.arr (kinds.qsort (· < ·) |>.map Json.str)),
    ]

def holesJson (holes : Array FragmentHole) : Array Json :=
  holes.map fun hole =>
    Json.mkObj [
      ("mvar_kind", hole.kind),
      ("kind", hole.kind),
      ("in_goals_after", hole.inGoalsAfter),
    ]

unsafe def main (args : List String) : IO Unit := do
  let projectId :: moduleName :: fileName :: _ := args
    | throw <| IO.userError "usage: PassB project_id module_name file.lean"

  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let input ← IO.FS.readFile fileName
  let inputCtx := Parser.mkInputContext input fileName
  let (header, parserState, headerMessages) ← Parser.parseHeader inputCtx
  let (env, headerMessages) ← Elab.processHeader header {} headerMessages inputCtx
  let initialState := { Command.mkState env headerMessages {} with infoState.enabled := true }
  let ordinal ← IO.mkRef (0 : Nat)
  let tacticRecordIndex ← IO.mkRef (0 : Nat)
  let termRecordIndex ← IO.mkRef (0 : Nat)
  let seenRawExprs ← IO.mkRef ({} : Std.HashMap String Bool)
  let identRefsByTactic ← IO.mkRef ({} : Std.HashMap Nat (Array Json))
  -- Stack is maintained by visitM': push in preNode, pop in postNode.
  let nodeStack ← IO.mkRef (#[] : Array ExportNodeFrame)
  -- The head is the next-child counter for the current parent.
  let siblingCounters ← IO.mkRef ([0] : List Nat)

  let processTree := fun (tree : InfoTree) => do
    tree.visitM'
      (preNode := fun _ info _ => do
        let nodeId ← ordinal.get
        ordinal.set (nodeId + 1)
        let stack ← nodeStack.get
        let parentNodeId := stack.back?.map (·.nodeId)
        let mut parentTacticId : Option Nat := none
        for frame in stack.reverse do
          if let some tacticId := frame.tacticRecordIndex then
            parentTacticId := some tacticId
            break
        let tacticRecordIndex? ←
          match info with
          | .ofTacticInfo _ => do
              let index ← tacticRecordIndex.get
              tacticRecordIndex.set (index + 1)
              pure (some index)
          | _ => pure none
        let inheritedRoot := stack.back?.bind (·.rootTacticId)
        let rootTacticId :=
          match tacticRecordIndex? with
          | some tacticId => some (inheritedRoot.getD tacticId)
          | none => inheritedRoot
        let counters ← siblingCounters.get
        let siblingIndex := counters.headD 0
        siblingCounters.set ((siblingIndex + 1) :: counters.drop 1)
        siblingCounters.modify (fun xs => 0 :: xs)
        nodeStack.modify (fun xs => xs.push {
          nodeId := nodeId
          parentNodeId := parentNodeId
          parentTacticId := parentTacticId
          rootTacticId := rootTacticId
          siblingIndex := siblingIndex
          tacticRecordIndex := tacticRecordIndex?
        })
        pure true)
      (postNode := fun ctx info _ => do
        let frames ← nodeStack.get
        let frame ← match frames.back? with
          | some frame => pure frame
          | none => throw <| IO.userError "PassB: InfoTree visitor stack underflow"
        let current := frame.nodeId
        match info with
        | .ofTacticInfo tactic =>
            let recordIndex := frame.tacticRecordIndex.getD 0
            let tacticText ← syntaxText ctx tactic.stx
            let sourceText := syntaxSourceText ctx tactic.stx
            let synthetic := !tactic.stx.getHeadInfo matches .original ..
            let declName := ctx.parentDecl?.map toString |>.getD "unknown"
            let mut assignments : Array Json := #[]
            let mut tacticUsedFVarOccs : Array (FVarId × String) := #[]
            let mut tacticUsedConstOccs : Array (Name × String) := #[]
            for mvarId in tactic.goalsBefore do
              match tactic.mctxAfter.getExprAssignmentCore? mvarId with
              | some expr =>
                  let goalDecl? := tactic.mctxBefore.findDecl? mvarId
                  let lctx := goalDecl?.map (·.lctx) |>.getD {}
                  let (fragment, holes) := instantiateFragment tactic.mctxAfter tactic.goalsAfter.toArray expr
                  let pretty ← exprText ctx lctx tactic.mctxAfter fragment
                  let (fvarOccs, constOccs) := collectUsage fragment "value"
                  for occ in fvarOccs do
                    if !tacticUsedFVarOccs.contains occ then
                      tacticUsedFVarOccs := tacticUsedFVarOccs.push occ
                  for occ in constOccs do
                    if !tacticUsedConstOccs.contains occ then
                      tacticUsedConstOccs := tacticUsedConstOccs.push occ
                  let fvarsJson ← aggregateFVarJson ctx lctx fvarOccs
                  let constsJson := aggregateConstJson constOccs
                  assignments := assignments.push <| Json.mkObj [
                    ("mvar_id", mvarId.name.toString),
                    ("kind", "direct"),
                    ("expr_pretty", pretty),
                    ("expr_id", rawExprId projectId declName s!"proof-term-{current}" fragment),
                    ("fragment_expr_id", rawExprId projectId declName s!"proof-term-{current}" fragment),
                    ("fragment_size", toJson (exprNodeCount fragment : Nat)),
                    ("consts", Json.arr constsJson),
                    ("fvars", Json.arr fvarsJson),
                    ("holes", Json.arr (holesJson holes)),
                    ("used_fvars", Json.arr fvarsJson),
                    ("used_consts", Json.arr constsJson),
                  ]
              | none =>
                  if tactic.mctxAfter.getDelayedMVarAssignmentCore? mvarId |>.isSome then
                    assignments := assignments.push <| Json.mkObj [
                      ("mvar_id", mvarId.name.toString),
                      ("kind", "delayed"),
                      ("expr_pretty", Json.null),
                    ]
                  else
                    assignments := assignments.push <| Json.mkObj [
                      ("mvar_id", mvarId.name.toString),
                      ("kind", "unassigned"),
                      ("expr_pretty", Json.null),
                    ]
            let tacticUsedFVars ← aggregateFVarJson ctx {} tacticUsedFVarOccs
            let tacticUsedConsts := aggregateConstJson tacticUsedConstOccs
            let mut goalsBefore : Array Json := #[]
            let isRootTactic := frame.parentTacticId.isNone
            let mut goalIndex := 0
            for mvarId in tactic.goalsBefore do
              goalsBefore := goalsBefore.push
                (← goalStateJson ctx projectId declName tactic.mctxBefore seenRawExprs mvarId
                    (isRootTactic && goalIndex == 0))
              goalIndex := goalIndex + 1
            let mut goalsAfter : Array Json := #[]
            for mvarId in tactic.goalsAfter do
              goalsAfter := goalsAfter.push
                (← goalStateJson ctx projectId declName tactic.mctxAfter seenRawExprs mvarId)
            let identRefsMap ← identRefsByTactic.get
            let identRefs := identRefsMap.get? recordIndex |>.getD #[]
            identRefsByTactic.set (identRefsMap.erase recordIndex)
            IO.println <| Json.mkObj [
              ("schema_version", toJson (3 : Nat)),
              ("extractor_version", "3.1"),
              ("record", "tactic"),
              ("project_id", projectId),
              ("module", moduleName),
              ("node_id", toJson (frame.nodeId : Nat)),
              ("parent_node_id", optionNatJson frame.parentNodeId),
              ("parent_tactic_id", optionNatJson frame.parentTacticId),
              ("root_tactic_id", optionNatJson frame.rootTacticId),
              ("is_root_tactic", Json.bool frame.parentTacticId.isNone),
              ("command_index", toJson (recordIndex : Nat)),
              ("sibling_index", toJson (frame.siblingIndex : Nat)),
              ("decl_name", declName),
              ("source_text", Json.str sourceText),
              ("tactic_text_pretty", Json.str tacticText),
              ("live", if assignments.isEmpty then Json.str "unknown" else Json.str "true"),
              ("live_reason", if assignments.isEmpty then Json.str "no_assignment_available" else Json.str "assignment_present"),
              ("record_index", recordIndex),
              ("ordinal", current),
              ("syntax_kind", tactic.stx.getKind.toString),
              ("tactic_text", Json.str sourceText),
              ("range", syntaxRangeJson ctx tactic.stx),
              ("synthetic_syntax", Json.bool synthetic),
              ("elaborator", tactic.elaborator.toString),
              ("goals_before", Json.arr goalsBefore),
              ("goals_after", Json.arr goalsAfter),
              ("assignments", Json.arr assignments),
              ("ident_refs", Json.arr identRefs),
              ("used_fvars", Json.arr tacticUsedFVars),
              ("used_consts", Json.arr tacticUsedConsts),
            ] |>.compress
        | .ofTermInfo term =>
            let recordIndex ← termRecordIndex.get
            termRecordIndex.set (recordIndex + 1)
            let declName := ctx.parentDecl?.map toString |>.getD "unknown"
            let exprPretty ← exprText ctx term.lctx ctx.mctx term.expr
            let exprRaw := rawExpr term.expr
            let (fvarOccs, constOccs) := collectUsage term.expr "value"
            let usedFVars ← aggregateFVarJson ctx term.lctx fvarOccs
            let usedConsts := aggregateConstJson constOccs
            let (expected, expectedTypeId, expectedTypeRaw) ←
              match term.expectedType? with
              | some expected => do
                  let pretty ← exprText ctx term.lctx ctx.mctx expected
                  pure (
                    pretty,
                    Json.str (rawExprId projectId declName s!"term-expected-{recordIndex}" expected),
                    Json.str (rawExpr expected)
                  )
              | none => pure ("<none>", Json.null, Json.null)
            let termSource := syntaxSourceText ctx term.stx
            let identLike := isIdentLikeSource term.stx termSource
            let identRef ←
              if identLike then
                let resolvedConst :=
                  match term.expr.getAppFn with
                  | .const name _ => Json.str name.toString
                  | _ =>
                      match term.expr.getUsedConstants[0]? with
                      | some name => Json.str name.toString
                      | none => Json.null
                let resolvedFVar :=
                  match term.expr with
                  | .fvar fvarId => Json.str fvarId.name.toString
                  | _ => Json.null
                let payload := Json.mkObj [
                  ("ident_text", Json.str (syntaxIdentText ctx term.stx)),
                  ("resolved_const", resolvedConst),
                  ("resolved_fvar", resolvedFVar),
                  ("range", syntaxRangeJson ctx term.stx),
                  ("parent_tactic_id", optionNatJson frame.parentTacticId),
                  ("in_simp_args", Json.null),
                ]
                if let some tacticId := frame.parentTacticId then
                  let map ← identRefsByTactic.get
                  let existing := map.get? tacticId |>.getD #[]
                  identRefsByTactic.set (map.insert tacticId (existing.push payload))
                pure payload
              else
                pure Json.null
            IO.println <| Json.mkObj [
              ("schema_version", toJson (3 : Nat)),
              ("extractor_version", "3.1"),
              ("record", "term"),
              ("project_id", projectId),
              ("module", moduleName),
              ("node_id", toJson (frame.nodeId : Nat)),
              ("parent_node_id", optionNatJson frame.parentNodeId),
              ("parent_tactic_id", optionNatJson frame.parentTacticId),
              ("root_tactic_id", optionNatJson frame.rootTacticId),
              ("command_index", toJson (recordIndex : Nat)),
              ("sibling_index", toJson (frame.siblingIndex : Nat)),
              ("decl_name", declName),
              ("record_index", recordIndex),
              ("ordinal", current),
              ("syntax_kind", term.stx.getKind.toString),
              ("term_text", Json.str termSource),
              ("ident_ref", identRef),
              ("expr_pretty", exprPretty),
              ("expr_id", rawExprId projectId declName s!"term-{recordIndex}" term.expr),
              ("expr_raw", exprRaw),
              ("used_fvars", Json.arr usedFVars),
              ("used_consts", Json.arr usedConsts),
              ("expected_type_pretty", expected),
              ("expected_type_expr_id", expectedTypeId),
              ("expected_type_expr_raw", expectedTypeRaw),
              ("range", syntaxRangeJson ctx term.stx),
              ("synthetic_syntax", Json.bool (!term.stx.getHeadInfo matches .original ..)),
              ("is_binder", Json.bool term.isBinder),
            ] |>.compress
        | .ofMacroExpansionInfo macroInfo =>
            let macroDeclName := ctx.parentDecl?.map toString |>.getD "unknown"
            IO.println <| Json.mkObj [
              ("schema_version", toJson (3 : Nat)),
              ("record", "macro"),
              ("project_id", projectId),
              ("module", moduleName),
              ("node_id", toJson (frame.nodeId : Nat)),
              ("parent_node_id", optionNatJson frame.parentNodeId),
              ("parent_tactic_id", optionNatJson frame.parentTacticId),
              ("root_tactic_id", optionNatJson frame.rootTacticId),
              ("command_index", toJson (0 : Nat)),
              ("sibling_index", toJson (frame.siblingIndex : Nat)),
              ("decl_name", macroDeclName),
              ("ordinal", current),
              ("syntax_kind", macroInfo.stx.getKind.toString),
              ("output_kind", macroInfo.output.getKind.toString),
              ("range", syntaxRangeJson ctx macroInfo.stx),
              ("synthetic_syntax", Json.bool (!macroInfo.stx.getHeadInfo matches .original ..)),
            ] |>.compress
        | _ => pure ()
        nodeStack.set frames.pop
        siblingCounters.modify (fun xs => xs.drop 1))

  let frontendContext : Frontend.Context := { inputCtx := inputCtx }
  let frontendStateRef ← IO.mkRef ({
    commandState := initialState
    parserState := parserState
    cmdPos := parserState.pos
  } : Frontend.State)
  let mut finished := false
  while !finished do
    let done ← Frontend.processCommand.run frontendContext frontendStateRef
    let frontendState ← frontendStateRef.get
    let commandState := frontendState.commandState
    for tree in commandState.infoState.trees do
      processTree tree
    frontendStateRef.set {
      frontendState with
      commandState := { commandState with infoState := { enabled := true } }
      commands := #[]
    }
    finished := done

  let frontendState ← frontendStateRef.get
  for message in frontendState.commandState.messages.toList do
    let text ← message.toString
    let pos := message.pos
    let endPos := message.endPos
    let rangeJson :=
      match endPos with
      | some e =>
          Json.mkObj [
            ("start", Json.mkObj [("line", pos.line), ("column", pos.column)]),
            ("end", Json.mkObj [("line", e.line), ("column", e.column)]),
          ]
      | none =>
          Json.mkObj [
            ("start", Json.mkObj [("line", pos.line), ("column", pos.column)]),
            ("end", Json.mkObj [("line", pos.line), ("column", pos.column)]),
          ]
    let kind :=
      if (text.toLower).contains "sorry" then "sorry"
      else if (text.toLower).contains "unused" then "unused"
      else if (text.toLower).contains "deprecated" then "deprecated"
      else if (text.toLower).contains "linter" then "linter"
      else "other"
    let recordKind :=
      if message.severity == MessageSeverity.error then "error" else "warning"
    IO.println <| Json.mkObj [
      ("schema_version", toJson (3 : Nat)),
      ("extractor_version", "3.1"),
      ("record", recordKind),
      ("project_id", projectId),
      ("module", moduleName),
      ("declaration", Json.null),
      ("message", text),
      ("severity", message.severity.toString),
      ("kind", kind),
      ("range", rangeJson),
    ] |>.compress
