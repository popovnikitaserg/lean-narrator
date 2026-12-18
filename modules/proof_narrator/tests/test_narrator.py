"""Тесты: python -m unittest discover -s tests"""
import copy
import json
import tempfile
import unittest
from pathlib import Path

from narrator.check import annotate, check_marks_preserved, check_story
from narrator.grammar import PhraseBank
from narrator.graph import ProofGraph
from narrator.story import COLLAPSE, Audience, Storyteller, decide_modes

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"


def load():
    g = ProofGraph.load(DATA / "elementary_card_bound.json")
    bank = PhraseBank(DATA / "phrasebank.json")
    auds = Audience.load_all(DATA / "audiences.json")
    return g, bank, auds


class TestStories(unittest.TestCase):
    def test_all_audiences_pass_check(self):
        g, bank, auds = load()
        for name, aud in auds.items():
            with self.subTest(audience=name):
                s = Storyteller(g, PhraseBank(DATA / "phrasebank.json")).tell(aud)
                rep = check_story(g, s)
                self.assertTrue(rep.ok, rep.problems)

    def test_school_hides_aux_but_keeps_them_traced(self):
        g, bank, auds = load()
        modes = decide_modes(g, auds["school"])
        aux = [n.id for n in g.nodes.values() if n.role == "aux" and n.kind != "mathlib"]
        self.assertTrue(all(modes[x] == COLLAPSE for x in aux))
        s = Storyteller(g, bank).tell(auds["school"])
        folded = {x for sent in s for x in sent.collapsed}
        self.assertEqual(folded, set(aux))

    def test_deterministic(self):
        g, _, auds = load()
        a = [x.text for x in Storyteller(g, PhraseBank(DATA / "phrasebank.json", seed=1)).tell(auds["student"])]
        b = [x.text for x in Storyteller(g, PhraseBank(DATA / "phrasebank.json", seed=1)).tell(auds["student"])]
        self.assertEqual(a, b)


class TestCheckerCatchesErrors(unittest.TestCase):
    """Проверка должна ловить испорченные изложения, иначе она ничего не гарантирует."""

    def setUp(self):
        self.g, self.bank, self.auds = load()
        self.s = Storyteller(self.g, self.bank).tell(self.auds["student"])

    def test_lost_node(self):
        broken = [x for x in self.s if "lin_ind" not in x.nodes]
        rep = check_story(self.g, broken)
        self.assertFalse(rep.ok)
        self.assertTrue(any("lin_ind" in p for p in rep.problems))

    def test_wrong_order(self):
        broken = copy.deepcopy(self.s)
        i = next(k for k, x in enumerate(broken) if "goal" in x.nodes)
        broken.insert(1, broken.pop(i))  # вывод сразу после формулировки цели
        self.assertFalse(check_story(self.g, broken).ok)

    def test_llm_dropped_mark(self):
        draft = annotate(self.s)
        damaged = draft.replace("⟦lin_ind⟧", "")
        self.assertFalse(check_marks_preserved(draft, damaged).ok)


class TestGraphValidation(unittest.TestCase):
    def test_cycle_rejected(self):
        raw = json.loads((DATA / "elementary_card_bound.json").read_text(encoding="utf-8"))
        p = next(n for n in raw["nodes"] if n["id"] == "P")
        p["deps"] = [{"id": "goal", "kind": "uses"}]
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as f:
            json.dump(raw, f, ensure_ascii=False)
        with self.assertRaises(ValueError):
            ProofGraph.load(f.name)


if __name__ == "__main__":
    unittest.main()
