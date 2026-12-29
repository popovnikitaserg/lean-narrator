"""Весь файл PolynomialIsolation.lean: макрокуски, два уровня, модель знаний читателя."""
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


def test_interleaved_chunks_preserve_proof_dependencies():
    rows = [
        ("lemma", "lemma", "part", []),
        ("definition", "definition", "setup", ["lemma"]),
        ("step", "step", "part", ["definition"]),
        ("theorem", "theorem", "goal", ["step"]),
    ]
    graph = ProofGraph.from_dict({
        "theorem": "Example.theorem",
        "chains": [
            {"id": c, "titles": {r: c for r in ("kid", "plain", "formal")}}
            for c in ("setup", "part", "goal")
        ],
        "nodes": [
            {"id": name, "lean": name, "kind": kind, "role": "main", "chain": chain,
             "function": "step", "deps": [{"id": d, "kind": "premise"} for d in deps],
             "texts": {r: name for r in ("kid", "plain", "formal")}}
            for name, kind, chain, deps in rows
        ],
    })
    teller = Storyteller(graph, PhraseBank(ROOT / "data" / "phrasebank.json"))
    audience = Audience.load_all(ROOT / "data" / "audiences.json")["student"]
    sentences = teller.tell(audience)
    assert any(chunk["interleaved"] for chunk in teller.chunk_log)
    assert [node for sentence in sentences for node in sentence.nodes] == [row[0] for row in rows]
    assert check_story(graph, sentences).ok


class TestWholeFile(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw, cls.rep = convert(RUN, None, TEXTS)
        cls.g = ProofGraph.from_dict(cls.raw)
        cls.auds = Audience.load_all(ROOT / "data" / "audiences.json")

    def tell(self, name):
        t = Storyteller(self.g, PhraseBank(ROOT / "data" / "phrasebank.json"))
        return t, t.tell(self.auds[name])

    def test_four_macro_chunks(self):
        chunks = {frozenset(c["results"]) for c in self.rep["chunks"]["chunks"]}
        self.assertIn(frozenset({"failure_gives_regime", "regime_precludes_bound"}), chunks)
        self.assertIn(frozenset({"equalLengthPairs_lower_bound_real"}), chunks)
        self.assertIn(frozenset({"eval_physicalSeparator", "isolation_zero_iff",
                                 "elementary_card_bound", "degree_isolationPolynomials"}), chunks)
        self.assertEqual(len(chunks), 4)

    def test_membership_is_not_one_to_one(self):
        self.assertGreater(len(self.g.nodes["distance_pos"].member_of), 1)

    def test_order_follows_reader_knowledge(self):
        first = {}
        for name in ("combinatorics", "algebra"):
            t, _ = self.tell(name)
            first[name] = [e["chunk"] for e in t.chunk_log if e["chunk"] != "setup"][0]
        self.assertEqual(first["combinatorics"], "chunk:equalLengthPairs_lower_bound_real")
        self.assertEqual(first["algebra"], "chunk:eval_physicalSeparator")

    def test_theorems_are_numbered_and_referenced(self):
        t, s = self.tell("student")
        goal = next(x for x in s if "elementary_card_bound" in x.nodes)
        self.assertTrue(goal.refs)
        self.assertIn("из утверждени", goal.text)
        # уровень теорем не пересказывается напоминаниями: напоминают только сущности
        theorem_texts = [n.texts["plain"] for n in self.g.nodes.values() if n.level == "theorem"]
        for x in s:
            if x.kind == "recall":
                self.assertFalse(any(tt in x.text for tt in theorem_texts), x.text)

    def test_reader_journal(self):
        t, _ = self.tell("combinatorics")
        sep = next(e for e in t.reader.journal if e["chunk"] == "chunk:eval_physicalSeparator")
        self.assertIn("linearIndependent_physicalSeparator", sep["introduced"])
        self.assertTrue(sep["relies_on_earlier"])

    def test_all_audiences_pass_check(self):
        for name in self.auds:
            with self.subTest(audience=name):
                _, s = self.tell(name)
                rep = check_story(self.g, s)
                self.assertTrue(rep.ok, rep.problems)


if __name__ == "__main__":
    unittest.main()
