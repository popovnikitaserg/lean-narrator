"""Синтетический вывод lean2graph для elementary_card_bound.

Lean в этой среде не устанавливается, поэтому настоящий запуск lean2graph невозможен.
Скрипт вызывает классы самого lean2graph (DeclarationDAG, ProofClaimGraph) на вручную
написанных записях, которые имитируют сырой экспорт Pass A / Pass B для
PolynomialIsolation.lean. Формат файлов на выходе — настоящий schema v2, содержимое —
приблизительное (имена и связи взяты из нашего ручного графа, а не из Lean).

Запуск (нужен установленный lean2graph):
    python tools/make_lean2graph_fixture.py tests/fixtures/lean2graph_synthetic
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

from lean2graph.graphs.declaration import DeclarationDAG
from lean2graph.graphs.proof_claim import ProofClaimGraph

PROJECT = "polyiso-synthetic"
NS = "OAI.ErdosDistinctDistances"
MOD = "PolynomialIsolation"


def n(x: str) -> str:
    return f"{NS}.{x}"


def ref(name: str, origin: str = "proof", **kw) -> dict:
    return {"const_name": name, "origin": origin, "count": 1, **kw}


EXT = {  # внешние константы: метаданные, которые lean2graph берёт из окружения
    "MvPolynomial.restrictDegree": {"kind": "def", "module": "Mathlib.RingTheory.MvPolynomial.Basic",
                                    "statement_pretty": "(σ R : Type) → ℕ → Submodule R (MvPolynomial σ R)"},
    "MvPolynomial.restrictTotalDegree_le_restrictDegree": {
        "kind": "theorem", "module": "Mathlib.RingTheory.MvPolynomial.Basic",
        "statement_pretty": "restrictTotalDegree σ R m ≤ restrictDegree σ R m"},
    "LinearIndependent.fintype_card_le_finrank": {
        "kind": "theorem", "module": "Mathlib.LinearAlgebra.Dimension.Finite",
        "statement_pretty": "LinearIndependent R b → Fintype.card ι ≤ finrank R M"},
    "dist_pos": {"kind": "theorem", "module": "Mathlib.Topology.MetricSpace.Pseudo.Defs",
                 "statement_pretty": "0 < dist x y ↔ x ≠ y"},
    "Finset.prod": {"kind": "def", "module": "Mathlib.Algebra.BigOperators.Group.Finset.Defs",
                    "statement_pretty": "Finset α → (α → β) → β"},
    "Finset.card": {"kind": "def", "module": "Mathlib.Data.Finset.Card",
                    "statement_pretty": "Finset α → ℕ"},
    "HMul.hMul": {"kind": "def", "module": "Init.Prelude", "statement_pretty": ""},
    "Eq.mpr": {"kind": "def", "module": "Init.Core", "statement_pretty": ""},
}


def ext_ref(name: str, origin: str = "proof") -> dict:
    return ref(name, origin, **EXT[name])


def line(k: int) -> dict:
    return {"start": {"line": k, "column": 0}, "end": {"line": k + 5, "column": 0}}


DECLS = [
    {"name": n("distances"), "kind": "def", "line": 20,
     "type_pretty": "Finset (Point d) → Finset ℝ",
     "docstring": "Множество расстояний между различными точками P.",
     "refs": [ref("Finset.card", "body") | EXT["Finset.card"]]},
    {"name": n("distance_pos"), "kind": "theorem", "line": 30,
     "type_pretty": "r ∈ distances P → 0 < r",
     "refs": [ref(n("distances"), "type"), ext_ref("dist_pos")]},
    {"name": n("mem_distances"), "kind": "theorem", "line": 40,
     "type_pretty": "r ∈ distances P ↔ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ dist p q = r",
     "refs": [ref(n("distances"), "type")]},
    {"name": n("squaredDistancePolynomial"), "kind": "def", "line": 50,
     "type_pretty": "Point d → MvPolynomial (Fin d) ℂ",
     "refs": [ext_ref("HMul.hMul", "body")]},
    {"name": n("separatorFactor"), "kind": "def", "line": 60,
     "type_pretty": "Point d → ℝ → MvPolynomial (Fin d) ℂ",
     "refs": [ref(n("squaredDistancePolynomial"), "body")]},
    {"name": n("physicalSeparator"), "kind": "def", "line": 70,
     "type_pretty": "Finset (Point d) → Point d → MvPolynomial (Fin d) ℂ",
     "refs": [ref(n("separatorFactor"), "body"), ref(n("distances"), "body"), ext_ref("Finset.prod", "body")]},
    {"name": n("degree_squaredDistancePolynomial"), "kind": "theorem", "line": 80,
     "type_pretty": "(squaredDistancePolynomial p).totalDegree ≤ 2",
     "refs": [ref(n("squaredDistancePolynomial"), "type")]},
    {"name": n("degree_separatorFactor"), "kind": "theorem", "line": 90,
     "type_pretty": "(separatorFactor p r).totalDegree ≤ 2",
     "refs": [ref(n("separatorFactor"), "type"), ref(n("degree_squaredDistancePolynomial"))]},
    {"name": n("degree_physicalSeparator"), "kind": "theorem", "line": 100,
     "type_pretty": "(physicalSeparator P p).totalDegree ≤ 2 * (distances P).card",
     "refs": [ref(n("physicalSeparator"), "type"), ref(n("degree_separatorFactor")), ext_ref("Eq.mpr")]},
    {"name": n("eval_physicalSeparator_self"), "kind": "theorem", "line": 110,
     "type_pretty": "eval p (physicalSeparator P p) = 1",
     "refs": [ref(n("physicalSeparator"), "type"), ref(n("distance_pos"))]},
    {"name": n("eval_physicalSeparator_ne"), "kind": "theorem", "line": 120,
     "type_pretty": "q ∈ P → q ≠ p → eval q (physicalSeparator P p) = 0",
     "refs": [ref(n("physicalSeparator"), "type"), ref(n("mem_distances"))]},
    {"name": n("linearIndependent_physicalSeparator"), "kind": "theorem", "line": 130,
     "type_pretty": "LinearIndependent ℂ (fun p : P => physicalSeparator P p)",
     "refs": [ref(n("eval_physicalSeparator_self")), ref(n("eval_physicalSeparator_ne"))]},
    {"name": n("finrank_restrictDegree"), "kind": "theorem", "line": 140,
     "type_pretty": "finrank ℂ (restrictDegree (Fin d) ℂ L) = (L + 1) ^ d",
     "refs": [ext_ref("MvPolynomial.restrictDegree", "type")]},
    {"name": n("elementary_card_bound"), "kind": "theorem", "line": 150,
     "type_pretty": "P.card ≤ (2 * (distances P).card + 1) ^ d",
     "refs": [ref(n("distances"), "type"), ref(n("degree_physicalSeparator")),
              ref(n("linearIndependent_physicalSeparator")), ref(n("finrank_restrictDegree")),
              ext_ref("MvPolynomial.restrictTotalDegree_le_restrictDegree"),
              ext_ref("LinearIndependent.fintype_card_le_finrank")]},
]


def records() -> list[dict]:
    out = []
    for d in DECLS:
        out.append({
            "name": d["name"], "kind": d["kind"], "module": MOD,
            "type_pretty": d["type_pretty"], "statement_pretty": d["type_pretty"],
            "docstring": d.get("docstring"), "range": line(d["line"]),
            "const_refs": d["refs"],
        })
    return out


def proof_steps() -> list[tuple[str, str]]:
    V = "restrictDegree (Fin d) ℂ (2 * (distances P).card)"
    steps = [
        {"ordinal": 1, "depth": 1, "scope_id": "root", "synthetic_syntax": False,
         "tactic_text": f"have hmem : ∀ p ∈ P, physicalSeparator P p ∈ {V} := by ...",
         "syntax_kind": "Lean.Parser.Tactic.tacticHave__", "range": line(151),
         "introduced_claims": [{"user_name": "hmem", "type_pretty": f"∀ p ∈ P, physicalSeparator P p ∈ {V}",
                                "scope_id": "root"}],
         "used_fvars": [], "assignments": [{"kind": "direct", "expr_pretty": "by ..."}],
         "used_consts": [n("degree_physicalSeparator"), "MvPolynomial.restrictTotalDegree_le_restrictDegree"]},
        {"ordinal": 2, "depth": 1, "scope_id": "root", "synthetic_syntax": False,
         "tactic_text": "have hli := linearIndependent_physicalSeparator P",
         "syntax_kind": "Lean.Parser.Tactic.tacticHave__", "range": line(153),
         "introduced_claims": [{"user_name": "hli",
                                "type_pretty": "LinearIndependent ℂ (fun p : P => physicalSeparator P p)",
                                "scope_id": "root"}],
         "used_fvars": [], "assignments": [{"kind": "direct", "expr_pretty": "linearIndependent_physicalSeparator P"}],
         "used_consts": [n("linearIndependent_physicalSeparator")]},
        {"ordinal": 3, "depth": 1, "scope_id": "root", "synthetic_syntax": False,
         "tactic_text": "simpa [finrank_restrictDegree] using hli.map_subtype hmem |>.fintype_card_le_finrank",
         "syntax_kind": "Mathlib.Tactic.simpa", "range": line(155),
         "goals_after": [], "used_fvars": ["hmem", "hli"],
         "assignments": [{"kind": "direct", "expr_pretty": "..."}],
         "used_consts": [n("finrank_restrictDegree"), "LinearIndependent.fintype_card_le_finrank"]},
    ]
    return [(f"step-{s['ordinal']}", json.dumps(s, ensure_ascii=False)) for s in steps]


def main(target: Path) -> None:
    graphs = target / PROJECT / "graphs"
    dag = DeclarationDAG(PROJECT)
    recs = records()
    dag.add_project_declarations(recs, source_files={})
    dag.write(graphs)

    known = {r["name"]: {**r, "project": True} for r in recs}
    known.update({k: {**v, "project": False} for k, v in EXT.items()})
    goal = next(r for r in recs if r["name"].endswith("elementary_card_bound"))
    pg = ProofClaimGraph(PROJECT, goal["name"])
    pg.add_declaration(
        {**goal, "statement_context": {
            "variables": [{"name": "d", "type_pretty": "ℕ"}, {"name": "P", "type_pretty": "Finset (Point d)"}],
            "assumptions": [], "goal_pretty": goal["type_pretty"]}},
        proof_steps(), [], known_declarations=known)
    pg.write(graphs / "proofs")
    (target / PROJECT / "SYNTHETIC.md").write_text(
        "Файлы построены классами lean2graph из вручную написанных записей "
        "(tools/make_lean2graph_fixture.py), а не из Lean. Формат настоящий, содержимое приблизительное.\n",
        encoding="utf-8")
    print("written:", *sorted(p.relative_to(target) for p in graphs.rglob("*.json")), sep="\n  ")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
