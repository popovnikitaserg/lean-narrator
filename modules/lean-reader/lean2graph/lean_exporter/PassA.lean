import Lean
import Lean.Elab.Frontend
import Lean.Elab.InfoTree
import Lean.Util.CollectAxioms

open Lean Elab

def jsonString (value : String) : Json := Json.str value

def positionJson (pos : Position) : Json :=
  Json.mkObj [
    ("line", pos.line),
    ("column", pos.column),
  ]

def rangeJson (ranges : DeclarationRanges) : Json :=
  Json.mkObj [
    ("range", Json.mkObj [
      ("start", positionJson ranges.range.pos),
      ("end", positionJson ranges.range.endPos),
    ]),
    ("selection", Json.mkObj [
      ("start", positionJson ranges.selectionRange.pos),
      ("end", positionJson ranges.selectionRange.endPos),
    ]),
  ]

def sourceRangeJson (ranges : DeclarationRanges) : Json :=
  Json.mkObj [
    ("start", positionJson ranges.range.pos),
    ("end", positionJson ranges.range.endPos),
  ]

def selectionRangeJson (ranges : DeclarationRanges) : Json :=
  Json.mkObj [
    ("start", positionJson ranges.selectionRange.pos),
    ("end", positionJson ranges.selectionRange.endPos),
  ]

def constantKind (env : Environment) (name : Name) (ci : ConstantInfo) : String :=
  if Lean.isClass env name then
    "class"
  else if Lean.isStructure env name then
    "structure"
  else if Lean.Meta.isInstanceCore env name then
    "instance"
  else
  match ci with
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def ppOptions : Options :=
  ({} : Options)
    |>.setBool `pp.explicit false
    |>.setBool `pp.universes false

def exprPretty (env : Environment) (expr : Expr) : IO String := do
  let format ← Lean.PrettyPrinter.ppExprLegacy env {} {} ppOptions expr
  pure format.pretty

def rawExpr (expr : Expr) : String :=
  s!"{repr expr}"

def rawExprId (projectId declName kind : String) (expr : Expr) : String :=
  s!"expr:{hash (rawExpr expr)}"

def nameLastString (name : Name) : Option String :=
  match name with
  | .str _ s => some s
  | _ => none

def auxKindOf (name : Name) : Option String :=
  match nameLastString name with
  | none => none
  | some s =>
      if s == "eq_def" || s == "eq_unfold" || Lean.Meta.isEqnReservedNameSuffix s then
        some "eq"
      else if s.startsWith "_proof_" || s.startsWith "proof_" then
        some "proof"
      else if s.startsWith "_simp_" || s.startsWith "simp_" then
        some "simp"
      else if s.startsWith "match_" then
        some "match"
      else if s == "_unfold" || s == "_sunfold" then
        some "unfold"
      else if s.startsWith "_" || s.contains '✝' then
        some "other"
      else none

def findParentCandidate (env : Environment) (name : Name) : Option Name :=
  let rec go (fuel : Nat) (candidate : Name) : Option Name :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
        let pfx := candidate.getPrefix
        if pfx.isAnonymous then none
        else
          let found1 := (env.setExporting false).find? pfx |>.isSome
          let found2 := env.find? pfx |>.isSome
          let found := found1 || found2
          if found then
            match auxKindOf pfx with
            | some _ => go fuel pfx
            | none => some pfx
          else go fuel pfx
  match privateToUserName? name with
  | some user => go 4 user
  | none => go 4 name

def auxInfo (env : Environment) (name : Name) : Option (Name × String) :=
  let kind? := auxKindOf name
  let isMatcher := Lean.Meta.isMatcherCore env name
  let isAuxRec := Lean.isAuxRecursor env name
  if kind?.isSome || isMatcher || isAuxRec || isPrivateName name || name.isInternal then
    let parent? := findParentCandidate env name
    match parent? with
    | some parent =>
        let kind := (kind?).getD (if isMatcher then "match" else "other")
        some (parent, kind)
    | none => none
  else none

def tailString (text : String) (limit : Nat) : String :=
  if text.length <= limit then text else String.Pos.Raw.extract text 0 ⟨limit⟩ ++ "..."

def classifyMessageKind (text : String) : String :=
  let lower := text.toLower
  if lower.contains "sorry" then "sorry"
  else if lower.contains "unused" then "unused"
  else if lower.contains "deprecated" then "deprecated"
  else if lower.contains "linter" then "linter"
  else "other"

def nonstandardAxioms (names : Array Name) : Array Name :=
  names.filter fun name =>
    !([`propext, `Classical.choice, `Quot.sound].contains name)

def collectTransitiveAxioms (env : Environment) (fileName : String)
    (inputCtx : Parser.InputContext) (name : Name) : IO (Array Name) := do
  try
    Lean.Core.CoreM.toIO' (Lean.collectAxioms name) {
      fileName := fileName
      fileMap := inputCtx.fileMap
    } { env := env }
  catch _ => pure #[]

def binderInfoName : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strict_implicit"
  | .instImplicit => "instance_implicit"

def statementContextJson (ctx : ContextInfo) (projectId declName : String)
    (type : Expr) : IO Json := do
  ctx.runMetaM {} do
    Lean.Meta.forallTelescope type fun fvars target => do
      let lctx : LocalContext ← getLCtx
      let mut variables : Array Json := #[]
      let mut assumptions : Array Json := #[]
      for fvar in fvars do
        let localDecl := lctx.getFVar! fvar
        let typePretty ← Lean.Meta.ppExpr localDecl.type
        let isAssumption ← Lean.Meta.isProp localDecl.type
        let (fvarId, userName, binderInfo) :=
          match localDecl with
          | .cdecl _ fvarId userName _ binderInfo _ =>
              (fvarId, userName, binderInfo)
          | .ldecl _ fvarId userName _ _ _ _ =>
              (fvarId, userName, BinderInfo.default)
        let declaration := Json.mkObj [
          ("fvar_id", fvarId.name.toString),
          ("name", userName.toString),
          ("type_pretty", typePretty.pretty),
          ("type_expr_id", rawExprId projectId declName "statement-local-type" localDecl.type),
          ("type_expr_raw", rawExpr localDecl.type),
          ("binder_info", binderInfoName binderInfo),
          ("inaccessible_name", Json.bool (userName.isAnonymous || userName.toString.contains '✝')),
        ]
        if isAssumption then
          assumptions := assumptions.push declaration
        else
          variables := variables.push declaration
      let goalPretty ← Lean.Meta.ppExpr target
      pure <| Json.mkObj [
        ("variables", Json.arr variables),
        ("assumptions", Json.arr assumptions),
        ("goal_pretty", goalPretty.pretty),
        ("goal_expr_id", rawExprId projectId declName "statement-goal" target),
        ("goal_expr_raw", rawExpr target),
      ]

structure RefMetadata where
  kind : String
  isInstance : Bool
  isClass : Bool
  isProjection : Bool
  isAutoGenerated : Bool
  module : Option String
  statementPretty : String
  docstring : Option String
  typeExprId : String
  typeExprRaw : String
  deriving Inhabited

def getRefMetadata (env : Environment) (projectId : String) (name : Name)
    (isExternal : Bool) : IO RefMetadata := do
  match env.find? name with
  | none => pure {
      kind := "unknown"
      isInstance := false
      isClass := false
      isProjection := false
      isAutoGenerated := false
      module := none
      statementPretty := ""
      docstring := none
      typeExprId := s!"expr:external:{name}:type"
      typeExprRaw := ""
    }
  | some ci =>
    let kind := constantKind env name ci
    let isInstance := Lean.Meta.isInstanceCore env name
    let isPrivate := isPrivateName name
    let isAux := (auxInfo env name).isSome || name.isInternal || isPrivate || Lean.isAuxRecursor env name
    let wantHeavy := (["theorem", "def", "axiom", "opaque"].contains kind) && !isInstance && !isAux
    let statementPretty ← if wantHeavy then exprPretty env ci.type else pure ""
    let docstring ← if wantHeavy then Lean.findDocString? env name else pure none
    let module := (env.header.moduleNames[·]!) <$> env.getModuleIdxFor? name
    pure {
      kind := kind
      isInstance := isInstance
      isClass := Lean.isClass env name
      isProjection := env.isProjectionFn name
      isAutoGenerated := name.isInternal || isPrivate || Lean.isAuxRecursor env name
      module := module.map toString
      statementPretty
      docstring
      typeExprId := rawExprId projectId name.toString "type" ci.type
      typeExprRaw := rawExpr ci.type
    }

def refChildren (expr : Expr) (usageKind : String) : Array (Expr × String) :=
  match expr with
  | .app fn arg => #[(fn, "applied_head"), (arg, "argument")]
  | .lam _ binding body _ => #[(binding, "type_level"), (body, usageKind)]
  | .forallE _ binding body _ => #[(binding, "type_level"), (body, "type_level")]
  | .letE _ type value body _ => #[(type, "type_level"), (value, "argument"), (body, usageKind)]
  | .mdata _ child => #[(child, usageKind)]
  | .proj _ _ child => #[(child, "argument")]
  | _ => #[]

partial def refPostorder (key : Expr × String) :
    StateM (Std.HashSet (Expr × String) × Array (Expr × String)) Unit := do
  if (← get).1.contains key then return
  modify fun (seen, nodes) => (seen.insert key, nodes)
  for child in refChildren key.1 key.2 do
    refPostorder child
  modify fun (seen, nodes) => (seen, nodes.push key)

def collectRefs (expr : Expr) (origin : String) (usageKind : String)
    (result : Std.HashMap (Name × String × String) Nat) :
    Std.HashMap (Name × String × String) Nat := Id.run do
  let root := (expr, usageKind)
  let (_, (_, nodes)) := (refPostorder root).run ({}, #[])
  let mut weights : Std.HashMap (Expr × String) Nat := {}
  weights := weights.insert root 1
  let mut result := result
  -- Propagate multiplicity from parents to children without expanding the shared terms.
  for key in nodes.reverse do
    let count := weights.getD key 0
    match key.1 with
    | .const name _ =>
        let ref := (name, origin, key.2)
        result := result.insert ref (result.getD ref 0 + count)
    | _ =>
        for child in refChildren key.1 key.2 do
          weights := weights.insert child (weights.getD child 0 + count)
  return result

def constantMetadataJson (env : Environment) (projectId moduleName : String)
    (name : Name) (metadata : RefMetadata) (auxParent : Option Name) (auxKind : Option String)
    (emitHeavy : Bool) : Json :=
  let isAux := auxParent.isSome || metadata.isAutoGenerated
  Json.mkObj [
    ("schema_version", toJson (3 : Nat)),
    ("extractor_version", Json.str "3.1"),
    ("record", Json.str "constant_meta"),
    ("project_id", projectId),
    ("module", moduleName),
    ("const_name", name.toString),
    ("kind", metadata.kind),
    ("module_name", metadata.module.map Json.str |>.getD Json.null),
    ("is_instance", Json.bool metadata.isInstance),
    ("is_class", Json.bool metadata.isClass),
    ("is_projection", Json.bool metadata.isProjection),
    ("is_auto_generated", Json.bool metadata.isAutoGenerated),
    ("is_auxiliary", Json.bool isAux),
    ("aux_parent", auxParent.map (fun n => Json.str n.toString) |>.getD Json.null),
    ("aux_kind", auxKind.map Json.str |>.getD Json.null),
    ("statement_pretty", if emitHeavy then Json.str metadata.statementPretty else Json.null),
    ("type_expr_id", metadata.typeExprId),
    ("type_expr_raw", metadata.typeExprRaw),
    ("docstring", if emitHeavy then metadata.docstring.map Json.str |>.getD Json.null else Json.null),
  ]

unsafe def main (args : List String) : IO Unit := do
  let projectId :: moduleName :: fileName :: _ := args
    | throw <| IO.userError "usage: PassA project_id module_name file.lean"

  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let importStart ← IO.monoMsNow
  let input ← IO.FS.readFile fileName
  let inputCtx := Parser.mkInputContext input fileName
  let (header, parserState, headerMessages) ← Parser.parseHeader inputCtx
  let (beforeEnv, headerMessages) ← Elab.processHeader header {} headerMessages inputCtx
  let importMs := (← IO.monoMsNow) - importStart
  let initialState := { Command.mkState beforeEnv headerMessages {} with infoState.enabled := true }
  let frontendContext : Frontend.Context := { inputCtx := inputCtx }
  let frontendStateRef ← IO.mkRef ({
    commandState := initialState
    parserState := parserState
    cmdPos := parserState.pos
  } : Frontend.State)
  let declarationContexts ← IO.mkRef ({} : Std.HashMap Name Json)
  let mut finished := false
  let mut frontendMs : Nat := 0
  let mut contextMs : Nat := 0
  while !finished do
    let commandStart ← IO.monoMsNow
    let done ← Frontend.processCommand.run frontendContext frontendStateRef
    let contextStart ← IO.monoMsNow
    frontendMs := frontendMs + (contextStart - commandStart)
    let frontendState ← frontendStateRef.get
    let commandState := frontendState.commandState
    let env := commandState.env
    for tree in commandState.infoState.trees do
      tree.visitM'
        (preNode := fun _ _ _ => pure true)
        (postNode := fun ctx _ _ => do
          if let some declName := ctx.parentDecl? then
            let contexts ← declarationContexts.get
            if !contexts.contains declName then
              if let some ci := env.find? declName then
                let statementContext ←
                  statementContextJson ctx projectId declName.toString ci.type
                declarationContexts.modify fun contexts =>
                  contexts.insert declName statementContext
          pure ())
    frontendStateRef.set {
      frontendState with
      commandState := { commandState with infoState := { enabled := true } }
      commands := #[]
    }
    finished := done
    contextMs := contextMs + ((← IO.monoMsNow) - contextStart)

  let exportStart ← IO.monoMsNow
  let frontendState ← frontendStateRef.get
  let commandState := frontendState.commandState
  for message in commandState.messages.toList do
    let text ← message.toString
    let pos := message.pos
    let rangeJson :=
      match message.endPos with
      | some e =>
          Json.mkObj [
            ("start", positionJson pos),
            ("end", positionJson e),
          ]
      | none =>
          Json.mkObj [
            ("start", positionJson pos),
            ("end", positionJson pos),
          ]
    if message.severity == MessageSeverity.error then
      IO.println <| Json.mkObj [
        ("schema_version", toJson (3 : Nat)),
        ("extractor_version", "3.1"),
        ("record", "error"),
        ("project_id", projectId),
        ("module", moduleName),
        ("message", text),
      ] |>.compress
    else if message.severity == MessageSeverity.warning then
      IO.println <| Json.mkObj [
        ("schema_version", toJson (3 : Nat)),
        ("extractor_version", "3.1"),
        ("record", "warning"),
        ("project_id", projectId),
        ("module", moduleName),
        ("declaration", Json.null),
        ("message", text),
        ("severity", message.severity.toString),
        ("kind", classifyMessageKind text),
        ("range", rangeJson),
      ] |>.compress

  let env := commandState.env
  let declarationContexts ← declarationContexts.get

  let metadataCacheRef ← IO.mkRef ({} : Std.HashMap Name RefMetadata)
  let emittedMeta ← IO.mkRef ({} : Std.HashMap Name Bool)
  for pair in env.constants.map₂.toList do
    let name := pair.1
    if beforeEnv.constants.find? name |>.isSome then
      continue
    if let some ci := env.find? name then
      let kind := constantKind env name ci
      let typeRefs := collectRefs ci.type "type" "type_level" {}
      let refsMap :=
        match ci.value? (allowOpaque := true) with
        | some value =>
          let origin := if kind == "def" || kind == "instance" || kind == "opaque" then "body" else "proof"
          collectRefs value origin "applied_head" typeRefs
        | none => typeRefs
      let mut refsJson : Array Json := #[]
      for key in refsMap.keys.toArray.qsort (fun (n, o, u) (n', o', u') =>
          if n != n' then n.toString < n'.toString else if o != o' then o < o' else u < u') do
        if let some count := refsMap.get? key then
          let (usedName, origin, usageKind) := key
          let cache ← metadataCacheRef.get
          let metadata ← match cache.get? usedName with
            | some metadata => pure metadata
            | none =>
              let metadata ← getRefMetadata env projectId usedName (beforeEnv.constants.find? usedName |>.isSome)
              metadataCacheRef.modify fun cache => cache.insert usedName metadata
              pure metadata
          let emitted ← emittedMeta.get
          if !emitted.contains usedName then
            emittedMeta.set (emitted.insert usedName true)
            let (auxParent, auxKind) := match auxInfo env usedName with
              | some (parent, auxKind) => (some parent, some auxKind)
              | none => (none, none)
            let emitHeavy :=
              (["theorem", "def", "axiom", "opaque"].contains metadata.kind) &&
              !metadata.isInstance && auxParent.isNone && !metadata.isAutoGenerated
            IO.println <| (constantMetadataJson env projectId moduleName usedName metadata
              auxParent auxKind emitHeavy) |>.compress
            if let some parent := auxParent then
              let emittedAfter ← emittedMeta.get
              if !emittedAfter.contains parent then
                emittedMeta.set (emittedAfter.insert parent true)
                let parentMeta ← getRefMetadata env projectId parent false
                let parentHeavy :=
                  (["theorem", "def", "axiom", "opaque"].contains parentMeta.kind) &&
                  !parentMeta.isInstance
                IO.println <| (constantMetadataJson env projectId moduleName parent parentMeta
                  none none parentHeavy) |>.compress
          refsJson := refsJson.push <| Json.mkObj [
            ("const_name", usedName.toString),
            ("origin", origin),
            ("usage_kind", usageKind),
            ("count", count),
          ]
      let mut axiomNames : Array Name := #[]
      let typeNames := ci.type.getUsedConstants
      let valueNames :=
        match ci.value? (allowOpaque := true) with
        | some value => value.getUsedConstants
        | none => #[]
      for usedName in typeNames ++ valueNames do
        if let some usedInfo := env.find? usedName then
          match usedInfo with
          | .axiomInfo _ =>
              if !axiomNames.contains usedName then
                axiomNames := axiomNames.push usedName
          | _ => pure ()
      let transitiveAxioms ← collectTransitiveAxioms env fileName inputCtx name
      let effectiveTransitive := if transitiveAxioms.isEmpty then axiomNames else transitiveAxioms
      let typePretty ← exprPretty env ci.type
      let typeExprId := rawExprId projectId name.toString "type" ci.type
      let statementContext := (declarationContexts.get? name).getD Json.null
      let valuePretty ← match ci.value? (allowOpaque := true) with
        | some value =>
            if kind == "def" || kind == "instance" || kind == "opaque" then do
              let text ← exprPretty env value
              pure (Json.str (tailString text 4000))
            else pure Json.null
        | none => pure Json.null
      let docstring ← Lean.findDocString? env name
      let declarationRanges? ← Lean.Core.CoreM.toIO' (findDeclarationRanges? name) {
        fileName := fileName
        fileMap := inputCtx.fileMap
      } { env := env }
      let isMatcher := Lean.Meta.isMatcherCore env name
      let isPrivate := isPrivateName name
      let (auxParent?, auxKind?) := match auxInfo env name with
        | some (parent, auxKind) => (some parent, some auxKind)
        | none => (none, none)
      let isAuxiliary :=
        auxParent?.isSome || name.isInternal || isMatcher || Lean.isAuxRecursor env name || isPrivate
      let fields : List (String × Json) := [
        ("schema_version", toJson (3 : Nat)),
        ("extractor_version", Json.str "3.1"),
        ("record", Json.str "declaration"),
        ("project_id", Json.str projectId),
        ("module", Json.str moduleName),
        ("name", Json.str name.toString),
        ("kind", Json.str kind),
        ("is_instance", Json.bool (Lean.Meta.isInstanceCore env name)),
        ("is_class", Json.bool (Lean.isClass env name)),
        ("is_projection", Json.bool (env.isProjectionFn name)),
        ("is_auto_generated", Json.bool (name.isInternal || isPrivate || isAuxiliary)),
        ("is_matcher", Json.bool isMatcher),
        ("is_auxiliary", Json.bool isAuxiliary),
        ("is_private", Json.bool isPrivate),
        ("aux_parent", auxParent?.map (fun n => Json.str n.toString) |>.getD Json.null),
        ("aux_kind", auxKind?.map Json.str |>.getD Json.null),
        ("folded_into", Json.null),
        ("is_unsafe", Json.bool ci.isUnsafe),
        ("is_partial", Json.bool ci.isPartial),
        ("statement_pretty", Json.str typePretty),
        ("type_pretty", Json.str typePretty),
        ("aux_statement_pretty", if isAuxiliary then Json.str typePretty else Json.null),
        ("type_expr_id", Json.str typeExprId),
        ("type_expr_raw", Json.str (rawExpr ci.type)),
        ("statement_context", statementContext),
        ("value_pretty", valuePretty),
        ("range", declarationRanges?.map sourceRangeJson |>.getD Json.null),
        ("name_range", declarationRanges?.map selectionRangeJson |>.getD Json.null),
        ("range_origin", Json.str (if declarationRanges?.isSome then "lean" else "none")),
        ("docstring", docstring.map Json.str |>.getD Json.null),
        ("axioms", Json.arr (effectiveTransitive.map (fun axiomName => Json.str axiomName.toString))),
        ("axioms_direct", Json.arr (axiomNames.map (fun axiomName => Json.str axiomName.toString))),
        ("axioms_transitive", Json.arr (effectiveTransitive.map (fun axiomName => Json.str axiomName.toString))),
        ("has_sorry", Json.bool (effectiveTransitive.contains `sorryAx)),
        ("uses_native_decide", Json.bool (effectiveTransitive.contains `Lean.ofReduceBool || effectiveTransitive.contains `Lean.trustCompiler)),
        ("nonstandard_axioms", Json.arr (nonstandardAxioms effectiveTransitive |>.map (fun axiomName => Json.str axiomName.toString))),
        ("const_refs", Json.arr refsJson),
        ("truncated", Json.bool false),
      ]
      IO.println <| Json.mkObj fields |>.compress
  let exportMs := (← IO.monoMsNow) - exportStart + contextMs
  IO.eprintln s!"lean2graph timing: import_ms={importMs} frontend_ms={frontendMs} export_ms={exportMs}"
