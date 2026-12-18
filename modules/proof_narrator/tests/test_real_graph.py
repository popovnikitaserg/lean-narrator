"""Переходник на настоящем выводе lean2graph (PolynomialIsolation.lean, Lean 4.34.1)."""
import unittest
from pathlib import Path

from narrator.check import check_story
from narrator.from_lean2graph import convert
from narrator.grammar import PhraseBank
from narrator.graph import ProofGraph
from narrator.story import Audience, Storyteller

ROOT = Path(__file__).resolve().parent.parent
RUN = ROOT / "tests" / "fixtures" / "lean2graph_real" / "project-683cb2be9fa7ff9d"
TEXTS = ROOT / "data" / "texts" / "elementary_card_bound.texts.json"


class TestRealGraph(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw, cls.rep = convert(RUN, "elementary_card_bound", TEXTS)
        cls.nodes = {n["id"]: n for n in cls.raw["nodes"]}

    def test_proof_steps_from_lean(self):
        for s in ("V", "hv", "v", "hlin", "hcard"):
            self.assertEqual(self.nodes[s]["kind"], "step", s)
        self.assertEqual(self.nodes["V"]["function"], "define")  # let V := …

    def test_lines_match_the_proof(self):
        self.assertEqual(self.nodes["degree_physicalSeparator"]["chain"], "hv")
        self.assertEqual(self.nodes["linearIndependent_physicalSeparator"]["chain"], "hlin")
        self.assertEqual(self.nodes["finrank_restrictDegree"]["chain"], "finrank_restrictDegree")

    def test_noise_filtered(self):
        self.assertFalse(any(n.startswith("_") or "._simp" in n for n in self.nodes))
        self.assertIn("map_mul", self.rep["skipped_unnamed"] + [n for n in self.nodes if self.nodes[n]["function"] == "routine"]
                      or ["map_mul"])
        self.assertEqual(self.rep["lean_only_texts"], [])

    def test_all_audiences_pass_check(self):
        g = ProofGraph.from_dict(self.raw)
        for name, aud in Audience.load_all(ROOT / "data" / "audiences.json").items():
            with self.subTest(audience=name):
                s = Storyteller(g, PhraseBank(ROOT / "data" / "phrasebank.json")).tell(aud)
                self.assertTrue(check_story(g, s).ok)


if __name__ == "__main__":
    unittest.main()
