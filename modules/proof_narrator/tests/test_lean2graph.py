"""Переходник lean2graph → нарратор на синтетическом выводе lean2graph (tests/fixtures)."""
import json
import shutil
import tempfile
import unittest
from pathlib import Path

from narrator.check import check_story
from narrator.from_lean2graph import convert
from narrator.grammar import PhraseBank
from narrator.graph import ProofGraph
from narrator.story import Audience, Storyteller

ROOT = Path(__file__).resolve().parent.parent
RUN = ROOT / "tests" / "fixtures" / "lean2graph_synthetic" / "polyiso-synthetic"
TEXTS = ROOT / "data" / "texts" / "elementary_card_bound.texts.json"


class TestConvert(unittest.TestCase):
    def test_selects_single_final_theorem_automatically(self):
        explicit, report = convert(RUN, "elementary_card_bound", TEXTS)
        automatic, automatic_report = convert(RUN, None, TEXTS)
        self.assertEqual(explicit, automatic)
        self.assertEqual(automatic_report["selected_declaration"], report["selected_declaration"])
        self.assertTrue(any(source.startswith("proofs/") for source in automatic_report["sources"]))

    def test_multiple_final_theorems_keep_project_overview(self):
        with tempfile.TemporaryDirectory() as tmp:
            run = Path(tmp) / "run"
            shutil.copytree(RUN, run)
            path = run / "graphs" / "declaration_dag.full.json"
            dag = json.loads(path.read_text(encoding="utf-8"))
            theorem = next(n for n in dag["nodes"] if n["name"].endswith(".elementary_card_bound"))
            dag["nodes"].append({**theorem, "id": "decl:example:Other.independent", "name": "Other.independent"})
            path.write_text(json.dumps(dag), encoding="utf-8")
            overview, report = convert(run, None, TEXTS)
            self.assertEqual(len(overview["goals"]), 2)
            self.assertIsNone(report["selected_declaration"])
            self.assertFalse(any(source.startswith("proofs/") for source in report["sources"]))

    def test_structure_from_lean2graph(self):
        raw, rep = convert(RUN, "elementary_card_bound", TEXTS)
        nodes = {n["id"]: n for n in raw["nodes"]}
        # have-шаги из proof-графа стали узлами, теорема опирается на них
        self.assertEqual(nodes["hmem"]["kind"], "step")
        goal_deps = {d["id"] for d in nodes["elementary_card_bound"]["deps"]}
        self.assertTrue({"hmem", "hli", "finrank_restrictDegree"} <= goal_deps)
        # инфраструктура и внешние определения отброшены и попали в отчёт
        self.assertIn("HMul.hMul", rep["skipped_infra"])
        self.assertIn("Finset.prod", rep["skipped_external"])
        self.assertNotIn("Finset.prod", nodes)
        # внешний факт Mathlib — отдельный узел-цитата
        self.assertEqual(nodes["fintype_card_le_finrank"]["kind"], "mathlib")
        self.assertEqual(rep["lean_only_texts"], [])

    def test_all_audiences_pass_check(self):
        raw, _ = convert(RUN, "elementary_card_bound", TEXTS)
        g = ProofGraph.from_dict(raw)
        for name, aud in Audience.load_all(ROOT / "data" / "audiences.json").items():
            with self.subTest(audience=name):
                s = Storyteller(g, PhraseBank(ROOT / "data" / "phrasebank.json")).tell(aud)
                rep = check_story(g, s)
                self.assertTrue(rep.ok, rep.problems)

    def test_without_texts_falls_back_to_lean(self):
        raw, rep = convert(RUN, "elementary_card_bound")
        self.assertEqual(len(rep["lean_only_texts"]), len(raw["nodes"]))
        g = ProofGraph.from_dict(raw)
        aud = Audience.load_all(ROOT / "data" / "audiences.json")["phd"]
        s = Storyteller(g, PhraseBank(ROOT / "data" / "phrasebank.json")).tell(aud)
        self.assertTrue(check_story(g, s).ok)

    def test_without_proof_graph_uses_dag(self):
        with tempfile.TemporaryDirectory() as tmp:
            run = Path(tmp) / "run"
            shutil.copytree(RUN, run)
            shutil.rmtree(run / "graphs" / "proofs")
            raw, rep = convert(run, "elementary_card_bound", TEXTS)
            self.assertTrue(any("proof-граф не найден" in w for w in rep["warnings"]))
            self.assertFalse(any(n["kind"] == "step" for n in raw["nodes"]))
            g = ProofGraph.from_dict(raw)
            aud = Audience.load_all(ROOT / "data" / "audiences.json")["student"]
            s = Storyteller(g, PhraseBank(ROOT / "data" / "phrasebank.json")).tell(aud)
            self.assertTrue(check_story(g, s).ok)

    def test_schema_v3_graphs_are_accepted(self):
        with tempfile.TemporaryDirectory() as tmp:
            run = Path(tmp) / "run"
            shutil.copytree(RUN, run)
            graph_files = [
                run / "graphs" / "declaration_dag.full.json",
                run / "graphs" / "proofs" / "OAI_ErdosDistinctDistances_elementary_card_bound.json",
            ]
            for path in graph_files:
                data = json.loads(path.read_text(encoding="utf-8"))
                data["schema_version"] = 3
                path.write_text(
                    json.dumps(data, ensure_ascii=False),
                    encoding="utf-8",
                )
            raw, _ = convert(run, "elementary_card_bound", TEXTS)
            self.assertIn("elementary_card_bound", {node["id"] for node in raw["nodes"]})

    def test_unknown_decl(self):
        with self.assertRaises(ValueError):
            convert(RUN, "no_such_theorem")


if __name__ == "__main__":
    unittest.main()
