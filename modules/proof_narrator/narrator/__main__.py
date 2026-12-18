"""Запуск: python -m narrator [--audience NAME|all] [--polish] [--seed N]
       python -m narrator --lean2graph DIR [--decl NAME] --texts FILE --out DIR

Без --decl при --lean2graph излагается весь файл: итоговые теоремы группируются в макрокуски.

Для каждой аудитории пишет в каталог вывода:
  <аудитория>.md           — чистый текст изложения;
  <аудитория>.annotated.md — тот же текст с метками узлов после каждого предложения;
  <аудитория>.plan.md      — порядок кусков и что читатель знал и узнал в каждом;
  <аудитория>.trace.json   — предложения, журнал читателя и результат проверки.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from .check import annotate, check_story, strip_marks
from .from_lean2graph import convert
from .grammar import PhraseBank
from .graph import ProofGraph
from .polish import polish
from .story import Audience, Storyteller, sentences_to_json

ROOT = Path(__file__).resolve().parent.parent


def render(sentences, graph, reg) -> str:
    """Абзацы по линиям доказательства; заголовок линии открывает абзац."""
    paras, cur, chain = [], [], None
    for s in sentences:
        if (s.kind == "intro" or s.chain != chain) and cur:
            paras.append(" ".join(cur))
            cur = []
        chain = s.chain
        cur.append(s.text)
    if cur:
        paras.append(" ".join(cur))
    return "\n\n".join(paras)


def plan_markdown(graph, aud, teller) -> str:
    """Порядок кусков и журнал знаний читателя — для обсуждения, а не для читателя."""
    num = teller.reader.numbers
    lines = [f"# План изложения: {aud.title}", "",
             f"Знакомые области в начале: {', '.join(aud.known_domains) or 'нет'}.", ""]
    for i, e in enumerate(teller.reader.journal, 1):
        dom = ", ".join(f"{k} {v:.0%}" for k, v in sorted(e["profile"].items(), key=lambda kv: -kv[1])) or "нет данных"
        known = ", ".join(f"{k} {v:.0%}" for k, v in e["known_domains_before"].items()) or "ничего"
        lines += [f"## {i}. {e['title']}", "",
                  f"- Области куска: {dom}.",
                  f"- Знакомство читателя с областями куска: {e['familiarity']:.0%}; знал до куска: {known}.",
                  f"- Новое в этом куске ({len(e['introduced'])}): " + ", ".join(
                      f"{x} [{num[x]}]" if x in num else x for x in e["introduced"]) + ".",
                  "- Опирается на изложенное раньше: " + (", ".join(
                      f"{x} [{num[x]}]" for x in e["relies_on_earlier"]) or "нет") + ".", ""]
    shared = [n for n in graph.nodes.values() if len(n.member_of) > 1]
    if shared:
        lines += ["## Узлы, общие для нескольких кусков", ""]
        lines += [f"- {n.id}: " + ", ".join(graph.chain_title(c, 'plain') for c in n.member_of) for n in shared]
    return "\n".join(lines) + "\n"


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--graph", default=ROOT / "data" / "elementary_card_bound.json")
    ap.add_argument("--audience", default="all")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--polish", action="store_true", help="сгладить язык через LLM (нужен ANTHROPIC_API_KEY)")
    ap.add_argument("--out", default=ROOT / "outputs")
    ap.add_argument("--lean2graph", metavar="DIR",
                    help="каталог запуска lean2graph (out/<project_id>); граф строится из него вместо --graph")
    ap.add_argument("--decl", help="имя теоремы для --lean2graph (полное или короткое); без него — весь файл")
    ap.add_argument("--texts", help="файл текстов узлов для --lean2graph (data/texts/*.texts.json)")
    args = ap.parse_args()

    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    if args.lean2graph:
        raw, conv = convert(args.lean2graph, args.decl, args.texts)
        stem = args.decl.rsplit(".", 1)[-1] if args.decl else "file"
        (out / f"{stem}.graph.json").write_text(json.dumps(raw, ensure_ascii=False, indent=2), encoding="utf-8")
        (out / f"{stem}.conversion.json").write_text(json.dumps(conv, ensure_ascii=False, indent=2), encoding="utf-8")
        print("lean2graph → граф: " + ", ".join(f"{k} {v}" for k, v in conv["stats"].items()))
        for w in conv["warnings"]:
            print("   !", w)
        graph = ProofGraph.from_dict(raw)
    else:
        graph = ProofGraph.load(args.graph)
    bank = PhraseBank(ROOT / "data" / "phrasebank.json", seed=args.seed)
    audiences = Audience.load_all(ROOT / "data" / "audiences.json")
    names = list(audiences) if args.audience == "all" else [args.audience]

    teller = Storyteller(graph, bank)
    all_ok = True
    for name in names:
        aud = audiences[name]
        sentences = teller.tell(aud)
        report = check_story(graph, sentences)
        all_ok &= report.ok

        annotated = annotate(sentences)
        status = "не запрашивалось"
        if args.polish:
            annotated, status = polish(annotated, aud.title)
        text = render(sentences, graph, aud.register) if not args.polish else strip_marks(annotated)

        header = f"# {graph.theorem} — {aud.title}\n\n"
        (out / f"{name}.md").write_text(header + text + "\n", encoding="utf-8")
        (out / f"{name}.annotated.md").write_text(header + annotated + "\n", encoding="utf-8")
        (out / f"{name}.trace.json").write_text(
            json.dumps({"audience": name, "check": report.__dict__, "polish": status,
                        "chunk_order": teller.chunk_log, "reader": teller.reader.journal,
                        "sentences": sentences_to_json(sentences)}, ensure_ascii=False, indent=2),
            encoding="utf-8")
        (out / f"{name}.plan.md").write_text(plan_markdown(graph, aud, teller), encoding="utf-8")

        mark = "OK" if report.ok else "ОШИБКИ"
        print(f"[{mark}] {aud.title}: " + ", ".join(f"{k} {v}" for k, v in report.stats.items())
              + f"; LLM: {status}")
        for p in report.problems:
            print("   -", p)
    raise SystemExit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
