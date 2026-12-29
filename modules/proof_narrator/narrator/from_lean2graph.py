"""Переходник: вывод lean2graph → граф для нарратора.

Источники в порядке приоритета из docs/FABULA_EXTRACTION.md:
  1. graphs/proofs/<decl>.json — шаги доказательства целевой теоремы (have-утверждения,
     claim -> inference -> claim, ссылки refs на объявления);
  2. graphs/declaration_dag.full.json — объявления и рёбра «зависимый -> зависимость»
     (proof_uses / type_uses / body_uses) для всего, на что ссылаются шаги.

Что берётся из lean2graph как факт: имена, типы объявлений, формулировки (statement_pretty),
зависимости, have-утверждения целевой теоремы, статус шагов (complete / partial).
Что достраивается здесь эвристически (и попадает в отчёт): role (main / aux), chain (линии),
function (функция изложения). Тексты для читателей берутся из файла текстов, если он есть;
иначе во всех регистрах стоит формулировка из Lean.
"""
from __future__ import annotations

import json
import re
from pathlib import Path

DEP_EDGES = {"proof_uses", "type_uses", "body_uses"}
INFRA_ROLES = {"notation_infra", "logic_infra", "automation_internal", "instance",
               "projection", "type_former", "constructor", "recursor"}
REGISTERS = ("kid", "plain", "formal")

DEFAULT_CHAIN_TITLES = {
    "setup": {"kid": "Сначала разберёмся, с чем работаем", "plain": "Определения и обозначения", "formal": "Определения"},
    "goal": {"kid": "Собираем всё вместе", "plain": "Сборка", "formal": "Завершение"},
}


def _load(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    if data.get("schema_version") not in {2, 3}:
        raise ValueError(
            f"{path.name}: ожидается schema_version 2 или 3, "
            f"получено {data.get('schema_version')}"
        )
    return data


def _short(name: str, namespace: str) -> str:
    if namespace and name.startswith(namespace + "."):
        return name[len(namespace) + 1:]
    return name.rsplit(".", 1)[-1]


def _line(rng) -> int | None:
    try:
        return int(rng["start"]["line"])
    except (TypeError, KeyError, ValueError):
        return None


def convert(run_dir: str | Path, decl: str | None, texts_path: str | Path | None = None) -> tuple[dict, dict]:
    """Возвращает (граф в формате нарратора, отчёт о преобразовании).

    decl — имя теоремы или None для автовыбора:
    итоговыми считаются все теоремы проекта, на которые не опираются другие объявления,
    единственная разбирается по шагам, несколько группируются в макрокуски (chunks.py).
    """
    run_dir = Path(run_dir)
    graphs = run_dir / "graphs" if (run_dir / "graphs").is_dir() else run_dir
    dag = _load(graphs / "declaration_dag.full.json")
    project_id = dag["project_id"]
    report: dict = {"project_id": project_id, "sources": ["declaration_dag.full.json"],
                    "heuristic_fields": ["role", "chain", "function", "domains"],
                    "skipped_external": set(), "skipped_infra": set(), "skipped_auto": set(),
                    "skipped_unnamed": set(), "no_proof_graph": [], "partial_steps": [],
                    "lean_only_texts": [], "warnings": []}

    dnodes = {n["id"]: n for n in dag["nodes"]}
    out_edges: dict[str, list[str]] = {}
    for e in dag["edges"]:
        if e.get("type") in DEP_EDGES:
            out_edges.setdefault(e["source"], []).append(e["target"])

    # --- целевая теорема или итоговые теоремы файла -------------------------
    if decl:
        own_nodes = [n for n in dag["nodes"] if n.get("project")]
        matches = (
            [n for n in own_nodes if n["name"] == decl]
            or [n for n in own_nodes if n["name"].endswith("." + decl)]
        )
        if len(matches) != 1:
            raise ValueError(f"объявление {decl!r} найдено {len(matches)} раз(а) в declaration DAG")
        targets = matches
    else:
        own = {i: n for i, n in dnodes.items() if n.get("project") and not _auto_generated(n)
               and n.get("target_role") not in INFRA_ROLES}
        used = {t for i in own for t in out_edges.get(i, []) if t in own and t != i}
        targets = sorted((n for i, n in own.items() if i not in used and n.get("kind") == "theorem"),
                         key=lambda n: (_line(n.get("range")) or 0, n["name"]))
        if not targets:
            raise ValueError("в файле не найдено итоговых теорем")
    target = targets[0]
    if not decl and len(targets) == 1:
        decl = target["name"]
    report["selected_declaration"] = target["name"] if decl else None
    namespace = target["name"].rsplit(".", 1)[0] if "." in target["name"] else ""

    nodes: dict[str, dict] = {}       # id нарратора -> узел
    decl_to_id: dict[str, str] = {}   # id в DAG -> id нарратора

    proof_text_cache: dict[str, str | None] = {}
    explicit: set[str] = set()  # внешние факты, применённые явно (не внутри simp/rw [...])

    def proof_text(name: str) -> str | None:
        """Текст всех тактик доказательства объявления (из его proof-графа), если он есть."""
        if name not in proof_text_cache:
            p = graphs / "proofs" / (name.replace(".", "_") + ".json")
            if p.exists():
                pg = json.loads(p.read_text(encoding="utf-8"))
                proof_text_cache[name] = "\n".join(
                    n.get("tactic_text") or "" for n in pg["nodes"] if n.get("kind") == "inference")
            else:
                proof_text_cache[name] = None
        return proof_text_cache[name]

    def nid_for_decl(dag_id: str, named_in: str | None) -> str | None:
        """Добавить объявление (и его зависимости) в граф; None, если оно отбрасывается.

        named_in — текст тактик того, кто ссылается. Внешний факт включается, только если
        автор назвал его в тексте доказательства; леммы, которые подставили simp и элаборация,
        отбрасываются (их сотни, для изложения это шум). None = текста нет, внешнее не берём.
        """
        d = dnodes.get(dag_id)
        if d is None:
            report["warnings"].append(f"ссылка на объявление вне DAG: {dag_id}")
            return None
        if _auto_generated(d):
            report["skipped_auto"].add(d["name"])
            return None
        role = d.get("target_role")
        if role in INFRA_ROLES:
            report["skipped_infra"].add(d["name"])
            return None
        project = bool(d.get("project"))
        if not project and role != "lemma":
            report["skipped_external"].add(d["name"])
            return None
        if not project and not decl:  # весь файл: изложение на уровне теорем, факты Mathlib не нужны
            report["skipped_unnamed"].add(d["name"])
            return None
        if not project and not (named_in and _mentions(named_in, d["name"])):
            report["skipped_unnamed"].add(d["name"])
            return None
        if not project and _named_explicitly(named_in, d["name"]):
            explicit.add(d["name"])
        if dag_id in decl_to_id:
            return decl_to_id[dag_id]
        nid = _short(d["name"], namespace)
        if nid in nodes:
            nid = d["name"]
        decl_to_id[dag_id] = nid
        is_def = d.get("kind") in {"def", "defn", "opaque", "instance"}
        nodes[nid] = {
            "id": nid, "lean": d["name"],
            "kind": "mathlib" if not project else ("definition" if is_def else "lemma"),
            "statement": d.get("statement_pretty") or d.get("type_pretty") or "",
            "docstring": d.get("docstring"),
            "line": _line(d.get("range")), "deps": [],
            "domains": _domain_profile(dag_id, out_edges, dnodes) if project else _domain_of(d),
        }
        if project:  # у внешних фактов зависимости не раскрываем
            text = proof_text(d["name"])
            if text is None and not is_def:
                report["no_proof_graph"].append(d["name"])
            for t in sorted(set(out_edges.get(dag_id, []))):
                c = nid_for_decl(t, text)
                if c and c != nid:
                    nodes[nid]["deps"].append({"id": c, "kind": "uses"})
        return nid

    def make_goal(t: dict) -> dict:
        return {"id": _short(t["name"], namespace), "lean": t["name"], "kind": "theorem",
                "statement": t.get("statement_pretty") or "", "docstring": t.get("docstring"),
                "line": _line(t.get("range")), "deps": [],
                "domains": _domain_profile(t["id"], out_edges, dnodes)}

    if not decl:  # весь файл: уровень теорем, без шагов внутри доказательств
        for t in targets:
            g = make_goal(t)
            decl_to_id[t["id"]] = g["id"]
            nodes[g["id"]] = g
        for t in targets:
            g = nodes[decl_to_id[t["id"]]]
            text = proof_text(t["name"])
            for dep in sorted(set(out_edges.get(t["id"], []))):
                c = nid_for_decl(dep, text)
                if c and c != g["id"] and all(x["id"] != c for x in g["deps"]):
                    g["deps"].append({"id": c, "kind": "uses"})
        return _finish(nodes, explicit, report, texts_path, project_id,
                       title=f"{namespace or project_id} (весь файл)", single=False)

    goal = make_goal(target)
    goal_id = goal["id"]
    goal_dep_order: list[str] = []

    # --- шаги доказательства (если есть proof-граф) -------------------------
    proof_path = graphs / "proofs" / (target["name"].replace(".", "_") + ".json")
    if proof_path.exists():
        pf = _load(proof_path)
        if pf.get("project_id") != project_id:
            raise ValueError("proof-граф и declaration DAG из разных запусков (project_id не совпадает)")
        report["sources"].append(f"proofs/{proof_path.name}")
        pn = {n["id"]: n for n in pf["nodes"]}
        premises: dict[str, list[str]] = {}
        refs: dict[str, list[str]] = {}
        concluded_by: dict[str, list[str]] = {}
        for e in pf["edges"]:
            k = e.get("kind")
            if k == "premise":
                premises.setdefault(e["target"], []).append(e["source"])
            elif k == "refs":
                refs.setdefault(e["source"], []).append(e["target"])
            elif k == "conclusion":
                concluded_by.setdefault(e["target"], []).append(e["source"])

        claim_ids: dict[str, str] = {}

        def nid_for_claim(cid: str) -> str | None:
            if cid in claim_ids:
                return claim_ids[cid]
            c = pn[cid]
            role = c.get("role")
            if role == "final_goal":
                return goal_id
            name = c.get("user_name") or cid.rsplit(":", 2)[-2] + "_" + cid.rsplit(":", 1)[-1]
            nid = name if name not in nodes else f"{goal_id}.{name}"
            claim_ids[cid] = nid
            is_ctx = role in {"variable", "assumption"}
            nodes[nid] = {"id": nid, "lean": f"{target['name']} / {name}",
                          "kind": "object" if is_ctx else "step",
                          "statement": c.get("statement_pretty") or "", "docstring": None,
                          # контекст формулировки идёт первым, в порядке объявления
                          "line": -1000 + len(claim_ids) if is_ctx else _line(c.get("range")),
                          "deps": []}
            if role not in {"variable", "assumption"}:
                nodes[nid]["deps"] = deps_of_claim(cid)
                tactic = " ".join((pn[i].get("tactic_text") or "") for i in concluded_by.get(cid, []))
                nodes[nid]["introduces"] = tactic.lstrip().startswith(("let ", "set "))
            return nid

        def deps_of_claim(cid: str) -> list[dict]:
            deps: list[dict] = []
            for inf in concluded_by.get(cid, []):
                i = pn[inf]
                if i.get("status") == "partial":
                    report["partial_steps"].append({"tactic": i.get("tactic_text"),
                                                    "reason": i.get("partial_reason")})
                for p in premises.get(inf, []):
                    x = nid_for_claim(p)
                    if x:
                        deps.append({"id": x, "kind": "premise"})
                for r in refs.get(inf, []):
                    name = pn.get(r, {}).get("name")
                    dag_id = r if r in dnodes else _find_decl(dnodes, name)
                    x = nid_for_decl(dag_id, i.get("tactic_text") or "") if dag_id else None
                    if dag_id is None:
                        report["warnings"].append(f"refs без узла в DAG: {name or r}")
                    if x:
                        deps.append({"id": x, "kind": "cites"})
            seen, uniq = set(), []
            for d in deps:
                if d["id"] not in seen:
                    seen.add(d["id"])
                    uniq.append(d)
            return uniq

        final = [n["id"] for n in pf["nodes"] if n.get("role") == "final_goal"]
        if len(final) != 1:
            raise ValueError(f"в proof-графе {len(final)} final_goal вместо одного")
        goal["deps"] = deps_of_claim(final[0])
        # переменные и допущения формулировки — контекст теоремы («Пусть P — …»)
        for c in pf["nodes"]:
            if c.get("kind") == "claim" and c.get("role") in {"variable", "assumption"} \
                    and c.get("introduced_by") == "statement":
                x = nid_for_claim(c["id"])
                if x and all(d["id"] != x for d in goal["deps"]):
                    goal["deps"].append({"id": x, "kind": "context"})
        # порядок линий: have-шаги в порядке появления, затем прочие опоры финального шага
        steps = sorted((v for v in nodes.values() if v["kind"] == "step"), key=lambda v: v["line"] or 0)
        goal_dep_order = [s["id"] for s in steps if any(d["id"] == s["id"] for d in goal["deps"])]
        goal_dep_order += [d["id"] for d in goal["deps"] if d["id"] not in goal_dep_order]
    else:
        report["warnings"].append("proof-граф не найден: шаги внутри теоремы не видны, берутся только зависимости из DAG")
        for t in sorted(set(out_edges.get(target["id"], []))):
            c = nid_for_decl(t, proof_text(target["name"]))
            if c:
                goal["deps"].append({"id": c, "kind": "uses"})
        goal_dep_order = [d["id"] for d in goal["deps"]]

    nodes[goal_id] = goal
    return _finish(nodes, explicit, report, texts_path, project_id, title=target["name"],
                   single=True, goal_dep_order=goal_dep_order)


def _finish(nodes: dict, explicit: set, report: dict, texts_path, project_id: str, title: str,
            single: bool, goal_dep_order: list[str] | None = None) -> tuple[dict, dict]:
    """Общая часть: эвристики role/function, линии или макрокуски, тексты, сборка графа."""

    # --- эвристики: role, function, chain ----------------------------------
    dependents: dict[str, list[str]] = {i: [] for i in nodes}
    for n in nodes.values():
        for d in n["deps"]:
            dependents[d["id"]].append(n["id"])

    for n in nodes.values():
        k = n["kind"]
        if k == "lemma":
            users = dependents[n["id"]]
            n["role"] = "aux" if len(users) == 1 and nodes[users[0]]["kind"] == "lemma" else "main"
        elif k == "mathlib":
            n["role"] = "aux"
        else:
            n["role"] = "main"
        n["function"] = _function(n, nodes)
        if k == "theorem" and not single:  # в файле итоговых теорем много: излагаем как утверждения
            n["function"] = _function({**n, "kind": "lemma"}, nodes)
        if k == "mathlib" and n["lean"] not in explicit:
            n["function"] = "routine"  # только переписывание в simp/rw: в тексте не цитируется

    def ancestors(i: str) -> list[str]:
        seen, stack = [], [d["id"] for d in nodes[i]["deps"]]
        while stack:
            x = stack.pop()
            if x not in seen:
                seen.append(x)
                stack.extend(d["id"] for d in nodes[x]["deps"])
        return seen

    overlay = {"nodes": {}, "chains": {}}
    if texts_path:
        overlay = json.loads(Path(texts_path).read_text(encoding="utf-8"))
        report["sources"].append(Path(texts_path).name)

    if single:
        # Линии: каждый have/let-шаг теоремы (по порядку в коде) вместе с ещё не занятыми
        # опорами; затем прочие опоры финального шага. Линия без собственных лемм (например,
        # «let V := …») не выделяется, а присоединяется к следующей.
        chains = ["setup"]
        for n in nodes.values():
            if n["kind"] in {"definition", "object"}:
                n["chain"] = "setup"
        steps_in_order = [s["id"] for s in sorted((v for v in nodes.values() if v["kind"] == "step"),
                                                  key=lambda v: v["line"] or 0)]
        heads = steps_in_order + [h for h in goal_dep_order if h not in steps_in_order]
        pending: list[str] = []
        for head in heads:
            if nodes[head]["kind"] in {"mathlib", "definition", "object"} or "chain" in nodes[head]:
                continue
            members = [head] + [x for x in ancestors(head)
                                if "chain" not in nodes[x] and nodes[x]["kind"] != "step" and x not in pending]
            pending += members
            if any(nodes[x]["kind"] == "lemma" for x in members):
                chains.append(head)
                for x in pending:
                    nodes[x]["chain"] = head
                pending = []
        for n in nodes.values():
            n.setdefault("chain", "goal")
        chains.append("goal")
        chains = [c for c in chains if any(n["chain"] == c for n in nodes.values())]
        chain_titles_map = {}
    else:
        from .chunks import cluster_results
        chains, chain_titles_map, chunk_report = cluster_results(nodes, overlay)
        report["chunks"] = chunk_report

    # --- тексты ------------------------------------------------------------
    routine = set(overlay.get("routine", []))
    for n in nodes.values():
        if n["kind"] == "mathlib" and (n["id"] in routine or n["lean"] in routine):
            n["function"] = "routine"  # редакторское решение в файле текстов: не цитировать
        if n["function"] == "routine":  # в тексте не появляется, человеческий текст не нужен
            n["texts"] = {r: n["statement"] or n["lean"] for r in REGISTERS}
            continue
        t = overlay["nodes"].get(n["id"]) or overlay["nodes"].get(n["lean"])
        if t:
            n["texts"] = {r: t.get(r) or n["statement"] for r in REGISTERS}
        else:
            base = n["statement"] or n["lean"]
            n["texts"] = {"kid": n["docstring"] or base, "plain": n["docstring"] or base, "formal": base}
            report["lean_only_texts"].append(n["id"])

    def chain_titles(c: str, i: int) -> dict:
        if c in chain_titles_map:
            return chain_titles_map[c]
        if c in overlay.get("chains", {}):
            return overlay["chains"][c]
        if c in DEFAULT_CHAIN_TITLES:
            return DEFAULT_CHAIN_TITLES[c]
        return {"kid": f"Часть {i}", "plain": f"Линия {i}", "formal": f"Линия {i}"}

    # --- порядок узлов (авторский: по строкам файла) -----------------------
    ordered = sorted(nodes.values(), key=lambda n: (n["kind"] == "theorem", n["line"] is None, n["line"] or 0, n["id"]))
    graph = {
        "theorem": title,
        "goals": [n["id"] for n in nodes.values() if n["kind"] == "theorem"],
        "source": f"lean2graph: {project_id}",
        "chains": [{"id": c, "titles": chain_titles(c, i)} for i, c in enumerate(chains)],
        "nodes": [{**{k: n[k] for k in ("id", "lean", "kind", "role", "chain", "function", "deps", "texts")},
                   "domains": n.get("domains", {}), "member_of": n.get("member_of", [n["chain"]])}
                  for n in ordered],
    }
    report["stats"] = {
        "узлов": len(nodes),
        "из DAG": sum(n["kind"] in {"definition", "lemma", "mathlib"} for n in nodes.values()),
        "шагов из proof-графа": sum(n["kind"] in {"step", "object"} for n in nodes.values()),
        "линий": len(chains),
        "без человеческого текста": len(report["lean_only_texts"]),
        "отброшено (автоматика/инфраструктура/неназванное)": (
            len(report["skipped_auto"]) + len(report["skipped_infra"]) + len(report["skipped_unnamed"])),
    }
    for k in ("skipped_external", "skipped_infra", "skipped_auto", "skipped_unnamed"):
        report[k] = sorted(report[k])
    return graph, report


# Области математики по модулям Mathlib (первое совпадение префикса). То, что не попало
# ни в одну область (Init, группы, кольца, числа, тактики), — «общее» и в профиль не входит.
DOMAINS = [
    ("многочлены", ("Mathlib.Algebra.MvPolynomial", "Mathlib.RingTheory.MvPolynomial",
                    "Mathlib.Algebra.Polynomial", "Mathlib.RingTheory.Polynomial",
                    "Mathlib.Algebra.MonoidAlgebra", "Mathlib.Data.Finsupp")),
    ("линейная алгебра", ("Mathlib.LinearAlgebra", "Mathlib.Algebra.Module")),
    ("анализ и пределы", ("Mathlib.Order.Filter", "Mathlib.Topology.Algebra", "Mathlib.Topology.UniformSpace",
                          "Mathlib.Topology.Order", "Mathlib.Topology.Instances", "Mathlib.Topology.Defs",
                          "Mathlib.Analysis.SpecialFunctions", "Mathlib.Analysis.Asymptotics")),
    ("геометрия и расстояния", ("Mathlib.Analysis.InnerProductSpace", "Mathlib.Analysis.Normed",
                                "Mathlib.Topology.MetricSpace", "Mathlib.Geometry")),
    ("комбинаторика и подсчёт", ("Mathlib.Combinatorics", "Mathlib.Data.Finset", "Mathlib.Data.Fintype",
                                 "Mathlib.Algebra.BigOperators", "Mathlib.Algebra.Order.Chebyshev")),
]


def _domain_of(d: dict) -> dict[str, int]:
    m = d.get("module") or ""
    for name, prefixes in DOMAINS:
        if m.startswith(prefixes):
            return {name: 1}
    return {}


def _domain_profile(dag_id: str, out_edges: dict, dnodes: dict) -> dict[str, int]:
    """Сколько внешних фактов из каждой области использует объявление (все рёбра, включая simp)."""
    prof: dict[str, int] = {}
    for t in set(out_edges.get(dag_id, [])):
        d = dnodes.get(t)
        if d and not d.get("project"):
            for k, v in _domain_of(d).items():
                prof[k] = prof.get(k, 0) + v
    return prof


def _auto_generated(d: dict) -> bool:
    """Служебные объявления, которые порождает Lean: _simp_1, _proof_1, eq_1, match_1 и т. п."""
    if d.get("is_auto_generated"):
        return True
    parts = d.get("name", "").split(".")
    return any(p.startswith("_") or re.fullmatch(r"(eq|match|proof)_\d+", p) for p in parts[1:])


def _named_explicitly(text: str | None, name: str) -> bool:
    """Назван ли факт вне списков [..] у simp/rw/simpa — то есть применён как довод."""
    if not text:
        return False
    outside = re.sub(r"\[[^\[\]]*\]", " ", text)
    return _mentions(outside, name)


def _mentions(text: str, name: str) -> bool:
    """Назван ли объявление в тексте тактик: полным именем или последней частью (dot-нотация)."""
    short = name.rsplit(".", 1)[-1]
    return any(re.search(r"(?<![\w'])" + re.escape(x) + r"(?![\w'])", text) for x in {name, short})


def _find_decl(dnodes: dict, name: str | None) -> str | None:
    if not name:
        return None
    for i, d in dnodes.items():
        if d.get("name") == name:
            return i
    return None


def _is_type(n: dict) -> bool:
    """Определение типа (например, Point : ℕ → Type) — это обозначение, а не конструкция."""
    return n["statement"].rstrip().endswith(("Type", "Prop")) or n["statement"].rstrip().endswith("Sort u")


def _function(n: dict, nodes: dict) -> str:
    """Функция изложения по типу узла и форме утверждения (эвристика)."""
    k, s = n["kind"], n["statement"]
    if k == "theorem":
        return "conclude"
    if k == "mathlib":
        return "cite"
    if k == "step" and n.get("introduces"):
        return "define"  # let/set внутри доказательства вводит обозначение
    if k in {"step", "object"}:
        return k
    if k == "definition":
        uses_def = any(nodes[d["id"]]["kind"] == "definition" and not _is_type(nodes[d["id"]])
                       for d in n["deps"])
        return "construct" if uses_def else "define"
    concl = s.split("→")[-1]  # заключение, без посылок вида «2 ≤ |P| →»
    if "eval" in concl:
        return "evaluate"
    if any(op in concl for op in ("≤", "<", "≥")) and "∈" not in concl.split("≤")[0]:
        return "bound"
    return "property"
