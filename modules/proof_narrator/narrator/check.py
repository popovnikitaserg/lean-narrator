"""Проверка изложения относительно графа.

Каждое содержательное предложение привязано к узлам графа, поэтому проверка механическая:
  1. полнота — каждый узел графа изложен, процитирован или явно свёрнут;
  2. порядок — ни один шаг не опирается на ещё не введённый узел;
  3. цель — последнее содержательное предложение излагает целевую теорему;
  4. разметка после LLM — набор и порядок ссылок на узлы не изменился.
"""
from __future__ import annotations

import re
from dataclasses import dataclass, field

from .graph import ProofGraph
from .story import Sentence

MARK = re.compile(r"⟦([^⟧]*)⟧")


@dataclass
class Report:
    ok: bool = True
    problems: list[str] = field(default_factory=list)
    stats: dict = field(default_factory=dict)

    def fail(self, msg: str) -> None:
        self.ok = False
        self.problems.append(msg)


def check_story(graph: ProofGraph, sentences: list[Sentence]) -> Report:
    r = Report()
    covered: set[str] = set()
    shown, folded = 0, 0
    for i, s in enumerate(sentences):
        for x in s.nodes + s.collapsed:
            if x not in graph.nodes:
                r.fail(f"предложение {i}: ссылка на несуществующий узел {x}")
                continue
            group = set(s.nodes) | set(s.collapsed)
            missing = [d for d in graph.nodes[x].dep_ids if d not in covered | group]
            if missing:
                r.fail(f"предложение {i}: {x} опирается на ещё не введённые {missing}")
        covered.update(s.nodes)
        covered.update(s.collapsed)
        shown += len(s.nodes)
        folded += len(s.collapsed)

    lost = sorted(set(graph.nodes) - covered)
    if lost:
        r.fail(f"узлы потеряны: {lost}")

    content = [s for s in sentences if s.nodes]
    if len(graph.goals) == 1 and (not content or graph.goal.id not in content[-1].nodes):
        r.fail("последнее содержательное предложение не излагает целевую теорему")
    told = {x for s in sentences for x in s.nodes}
    for g in graph.goals:
        if g.id not in told:
            r.fail(f"итоговая теорема {g.id} не изложена явно")

    r.stats = {
        "узлов в графе": len(graph.nodes),
        "изложено явно": shown,
        "свёрнуто": folded,
        "предложений": len(sentences),
    }
    return r


def annotate(sentences: list[Sentence]) -> str:
    """Текст с метками ⟦узлы|+свёрнутые⟧ после каждого предложения — вход для LLM и проверки."""
    lines = []
    for s in sentences:
        tag = ",".join(s.nodes) + ("|+" + ",".join(s.collapsed) if s.collapsed else "")
        lines.append(f"{s.text} ⟦{tag}⟧" if tag else s.text)
    return "\n".join(lines)


def check_marks_preserved(before: str, after: str) -> Report:
    r = Report()
    a, b = MARK.findall(before), MARK.findall(after)
    if a != b:
        r.fail(f"LLM изменила разметку узлов: было {a}, стало {b}")
    return r


def strip_marks(text: str) -> str:
    return re.sub(r"\s*⟦[^⟧]*⟧", "", text)
