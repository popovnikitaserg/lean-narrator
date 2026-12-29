"""Сюжет: от графа (фабулы) к последовательности предложений для конкретного читателя.

Три техники из обзора:
  * модель аудитории (правило P.rex): для каждого узла решаем — рассказать, сослаться
    как на известное, процитировать внешний факт или свернуть в соседний шаг;
  * драма-менеджер (Façade): из частичного порядка графа выбираем один линейный порядок,
    предпочитая продолжать текущую мысль (локальный фокус, как в PROVERB);
  * storylets: каждое предложение — фрагмент с предусловием «все опоры уже введены».
    Предусловие проверяется при выпуске; нарушение = ошибка движка, а не текста.

Организация на уровнях: утверждения и сущности (шаги, определения) → теоремы (леммы
нумеруются при первом изложении, дальше на них ссылаются по номеру, без повторения) →
макрокуски (порядок кусков выбирается по тому, что читатель уже знает).

Модель знаний читателя (ReaderState) ведётся по ходу текста: что он знал в начале,
какие узлы и области узнал, на что из уже известного опирается каждый кусок.
"""
from __future__ import annotations

import json
from dataclasses import dataclass, field, asdict
from pathlib import Path

from .chunks import order_chunks
from .grammar import PhraseBank
from .graph import ProofGraph

# режимы подачи узла
NARRATE = "narrate"    # отдельное предложение с утверждением
KNOWN = "known"        # читатель это знает: короткая ссылка
CITE = "cite"          # внешний факт (Mathlib): цитата перед шагом, который его использует
COLLAPSE = "collapse"  # деталь не показывается, но привязана к шагу, который на неё опирается


@dataclass
class Audience:
    name: str
    title: str
    register: str
    show_roles: list[str]
    known: list[str]
    goal_first: bool
    chain_intros: bool
    recall_distance: int
    mark_omitted: bool
    cite_level: str = "all"  # all | steps
    known_domains: list[str] = field(default_factory=list)  # знакомые области математики

    @classmethod
    def load_all(cls, path: str | Path) -> dict[str, "Audience"]:
        raw = json.loads(Path(path).read_text(encoding="utf-8"))
        return {k: cls(name=k, **v) for k, v in raw.items()}


@dataclass
class Sentence:
    text: str
    function: str
    nodes: list[str] = field(default_factory=list)      # узлы, которые это предложение излагает
    collapsed: list[str] = field(default_factory=list)  # свёрнутые узлы, привязанные сюда
    kind: str = "content"                               # content | announce | intro | recall | omitted
    chain: str = ""
    refs: list[str] = field(default_factory=list)        # на какие уже изложенные теоремы ссылается


@dataclass
class ReaderState:
    """Что читатель знает в данный момент текста."""
    known_nodes: set[str]
    known_domains: dict[str, float]
    numbers: dict[str, int] = field(default_factory=dict)  # узел уровня теорем -> номер
    journal: list[dict] = field(default_factory=list)       # по кускам: что узнал, на что опирался

    def snapshot_domains(self) -> dict[str, float]:
        return {k: round(v, 2) for k, v in self.known_domains.items() if v}


def decide_modes(graph: ProofGraph, aud: Audience) -> dict[str, str]:
    """Правило P.rex: для каждого шага — самое абстрактное обоснование, известное читателю."""
    modes = {}
    known = set(aud.known)
    for n in graph.nodes.values():
        short = n.lean.rsplit(".", 1)[-1]
        if n.kind == "theorem":
            modes[n.id] = NARRATE
        elif n.kind == "mathlib":
            modes[n.id] = COLLAPSE if n.function == "routine" else CITE
        elif n.id in known or short in known:
            modes[n.id] = KNOWN
        elif n.role not in aud.show_roles:
            modes[n.id] = COLLAPSE
        else:
            modes[n.id] = NARRATE
    children = graph.children()
    # cite_level "steps": цитировать только факты, на которые прямо опираются шаги теоремы
    if aud.cite_level == "steps":
        for n in graph.nodes.values():
            if modes[n.id] == CITE and not any(graph.nodes[c].kind in ("step", "theorem") for c in children[n.id]):
                modes[n.id] = COLLAPSE
    # внешний факт, нужный только спрятанным деталям, тоже прячется
    for n in graph.nodes.values():
        if modes[n.id] == CITE and children[n.id] and all(modes[c] in (COLLAPSE, KNOWN) for c in children[n.id]):
            modes[n.id] = COLLAPSE
    return modes


class Storyteller:
    def __init__(self, graph: ProofGraph, bank: PhraseBank):
        self.g = graph
        self.bank = bank

    # --- драма-менеджер ------------------------------------------------
    def plan_chunks(self, modes: dict[str, str], aud: Audience):
        """Порядок макрокусков для читателя и «дом» каждого узла с нечётким членством.

        Зависимости между кусками берутся по узлам с одним домом (общие узлы и внешние
        факты не учитываются); общий узел излагается в первом по порядку из своих кусков.
        """
        ids = [c["id"] for c in self.g.chains]
        used = {c for n in self.g.nodes.values() for c in n.member_of}
        ids = [c for c in ids if c in used]
        deps: dict[str, set[str]] = {c: set() for c in ids}
        for n in self.g.nodes.values():
            if n.kind == "mathlib" or len(n.member_of) != 1:
                continue
            for d in n.dep_ids:
                m = self.g.nodes[d]
                if m.kind != "mathlib" and len(m.member_of) == 1 and m.member_of[0] != n.member_of[0]:
                    deps[n.member_of[0]].add(m.member_of[0])
        if "setup" in deps and not deps["setup"]:
            for c in ids:
                if c != "setup":
                    deps[c].add("setup")
        profiles: dict[str, dict] = {c: {} for c in ids}
        for n in self.g.nodes.values():
            for c in n.member_of:
                for k, v in n.domains.items():
                    profiles[c][k] = profiles[c].get(k, 0) + v
        profiles = {c: ({k: v / sum(p.values()) for k, v in p.items()} if p else {}) for c, p in profiles.items()}
        start = {d: 1.0 for d in aud.known_domains}
        first_step: dict[str, int] = {}
        for i, node_id in enumerate(self.g.topological_order()):
            for c in self.g.nodes[node_id].member_of:
                first_step.setdefault(c, i)
        order, log = order_chunks(
            deps, profiles, {c: i for i, c in enumerate(ids)}, start, fallback_rank=first_step,
        )
        rank = {c: i for i, c in enumerate(order)}
        chain_of = {}
        for n in self.g.nodes.values():
            chain_of[n.id] = min(n.member_of, key=lambda c: rank.get(c, len(rank)))
        return order, rank, chain_of, log, profiles

    def plan_order(self, modes: dict[str, str], rank=None, chain_of=None) -> list[str]:
        """Линейный порядок из частичного: Кан с приоритетом локального фокуса.

        Среди готовых узлов берём тот, что опирается на только что изложенный узел;
        иначе — узел текущей линии; иначе — следующую линию по порядку.
        Узлы CITE/COLLAPSE не двигают фокус: они выпускаются вместе с зависимым шагом.
        """
        indeg = {i: len(n.dep_ids) for i, n in self.g.nodes.items()}
        children = self.g.children()
        ready = {i for i, k in indeg.items() if k == 0}
        chain_of = chain_of or {i: n.chain for i, n in self.g.nodes.items()}
        rank = rank or {c["id"]: i for i, c in enumerate(self.g.chains)}
        last, chain = None, min(rank, key=rank.get)
        order = []
        while ready:
            def key(i: str):
                n = self.g.nodes[i]
                visible = modes[i] in (NARRATE, KNOWN)
                return (
                    0 if not visible else 1,                         # невидимые не мешают фокусу
                    0 if chain_of[i] == chain else 1,                # дорассказать текущую линию
                    rank[chain_of[i]],                               # линии — в выбранном порядке
                    0 if (last and last in n.dep_ids) else 1,        # локальный фокус внутри линии
                    n.index,
                )
            x = min(ready, key=key)
            ready.remove(x)
            order.append(x)
            if modes[x] in (NARRATE, KNOWN):
                last, chain = x, chain_of[x]
            for c in children[x]:
                indeg[c] -= 1
                if indeg[c] == 0:
                    ready.add(c)
        return order

    # --- storylets ------------------------------------------------------
    def _slots(self, node_id: str, aud: Audience) -> dict[str, str]:
        n = self.g.nodes[node_id]
        ns = self.g.theorem.rsplit(".", 1)[0] + "." if "." in self.g.theorem else ""
        lean = n.lean[len(ns):] if ns and n.lean.startswith(ns) else n.lean  # без namespace теоремы
        return {"text": n.texts[aud.register], "lean": lean}

    def tell(self, aud: Audience) -> list[Sentence]:
        modes = decide_modes(self.g, aud)
        chunk_order, rank, chain_of, chunk_log, profiles = self.plan_chunks(modes, aud)
        order = self.plan_order(modes, rank, chain_of)
        reg = aud.register
        out: list[Sentence] = []
        covered: set[str] = set()       # узлы, уже введённые в текст (в любом режиме)
        emitted_at: dict[str, int] = {}  # узел -> номер предложения, где он изложен
        pending: list[str] = []          # CITE/COLLAPSE, ждущие зависимого шага
        current_chain = None
        omitted_marked: set[str] = set()
        children = self.g.children()
        recalled_chains: set[str] = set()
        reader = ReaderState(known_nodes=set(aud.known), known_domains={d: 1.0 for d in aud.known_domains})
        chunk_entry: dict | None = None
        self.reader = reader
        self.chunk_log = chunk_log

        goals = self.g.goals
        if aud.goal_first and len(goals) == 1:
            out.append(Sentence(
                self.bank.expand(reg, "announce", self._slots(goals[0].id, aud), key=goals[0].id),
                "announce", kind="announce", chain="goal"))
        elif len(goals) > 1:
            out.append(Sentence(self.bank.expand(reg, "announce_many", {}), "announce_many", kind="announce"))

        for x in order:
            n = self.g.nodes[x]
            if modes[x] in (CITE, COLLAPSE):
                pending.append(x)
                continue

            # привязываем к шагу ожидающие узлы, на которые он опирается
            anc = self.g.ancestors(x)
            attach = [p for p in pending if p in anc]
            pending = [p for p in pending if p not in anc]
            cites = [p for p in attach if modes[p] == CITE]
            collapsed = [p for p in attach if modes[p] == COLLAPSE]

            home = chain_of[x]
            # заголовок линии (waypoint) и запись в журнал читателя
            if home != current_chain:
                if current_chain is not None:  # прочитанный кусок делает свои области знакомее
                    for dom, w in profiles.get(current_chain, {}).items():
                        reader.known_domains[dom] = min(1.0, reader.known_domains.get(dom, 0.0) + 0.5 * w)
                current_chain = home
                entry = next((e for e in chunk_log if e["chunk"] == home), {})
                chunk_entry = {"chunk": home, "title": self.g.chain_title(home, "plain"),
                               "familiarity": entry.get("familiarity", 0.0),
                               "known_domains_before": reader.snapshot_domains(),
                               "profile": {k: round(v, 2) for k, v in profiles.get(home, {}).items()},
                               "introduced": [], "relies_on_earlier": []}
                reader.journal.append(chunk_entry)
                if aud.chain_intros:
                    out.append(Sentence(
                        self.bank.expand(reg, "chain_intro", {"title": self.g.chain_title(home, reg)}),
                        "chain_intro", kind="intro", chain=home))

            for c in cites:
                self._check_pre(c, covered, set())
                out.append(Sentence(
                    self.bank.expand(reg, "cite", self._slots(c, aud), key=c),
                    "cite", nodes=[c], chain=home))
                covered.add(c)
                emitted_at[c] = len(out) - 1

            # ретроспекция (Bae & Young): напомнить опору из другой линии, изложенную давно
            # (только для сущностей: на теоремы ссылаемся по номеру, не повторяя их)
            if aud.recall_distance and home not in recalled_chains:
                for d in n.dep_ids:
                    if d in emitted_at and modes[d] == NARRATE \
                            and self.g.nodes[d].level == "entity" \
                            and chain_of[d] != home \
                            and self.g.nodes[d].function not in ("construct", "object") \
                            and len(children[d]) < 5 \
                            and not (self.g.nodes[d].kind == "step" and self.g.nodes[d].function == "define") \
                            and len(out) - emitted_at[d] > aud.recall_distance \
                            and self.g.nodes[d].role == "main":
                        out.append(Sentence(
                            self.bank.expand(reg, "recall", self._slots(d, aud), key="recall" + d),
                            "recall", kind="recall", chain=home))
                        emitted_at[d] = len(out) - 1
                        recalled_chains.add(home)  # не больше одного напоминания на линию
                        break

            self._check_pre(x, covered, set(collapsed), collapsed)
            func = "known" if modes[x] == KNOWN else n.function
            if not self.bank.has(reg, func):
                func = "step"
            text = self.bank.expand(reg, func, self._slots(x, aud), key=x)
            refs = []
            if n.level == "theorem" and n.kind != "mathlib":
                # уровень теорем: номер при первом изложении и ссылки на уже доказанные теоремы
                refs = [d for d in n.dep_ids if d in reader.numbers]
                reader.numbers[x] = len(reader.numbers) + 1
                text = self._labelled(text, x, refs, reader, reg)
                if chunk_entry is not None:
                    chunk_entry["relies_on_earlier"] += [
                        d for d in refs if chain_of[d] != home and d not in chunk_entry["relies_on_earlier"]]
            out.append(Sentence(text, func, nodes=[x], collapsed=collapsed, chain=home, refs=refs))
            covered.add(x)
            covered.update(collapsed)
            emitted_at[x] = len(out) - 1
            if x not in reader.known_nodes and chunk_entry is not None:
                chunk_entry["introduced"].append(x)
            reader.known_nodes.add(x)
            reader.known_nodes.update(collapsed)

            if collapsed and aud.mark_omitted and home not in omitted_marked:
                omitted_marked.add(home)
                out.append(Sentence(self.bank.expand(reg, "omitted", {}, key=home),
                                    "omitted", kind="omitted", chain=home))

        if pending:
            raise RuntimeError(f"узлы без зависимого шага остались неизложенными: {pending}")
        if current_chain is not None:
            for dom, w in profiles.get(current_chain, {}).items():
                reader.known_domains[dom] = min(1.0, reader.known_domains.get(dom, 0.0) + 0.5 * w)
        return out

    def _labelled(self, text: str, x: str, refs: list[str], reader: ReaderState, reg: str) -> str:
        """Добавить к предложению номер теоремы и ссылки: «… (лемма 5, из утверждений 2 и 3).»"""
        n = self.g.nodes[x]
        k = reader.numbers[x]
        label = self.bank.expand(reg, "label_theorem" if n.kind == "theorem" else "label_lemma", {"k": str(k)}, cap=False)
        if refs:
            nums = [str(reader.numbers[r]) for r in refs]
            listed = nums[0] if len(nums) == 1 else ", ".join(nums[:-1]) + " и " + nums[-1]
            label = self.bank.expand(reg, "with_refs_one" if len(nums) == 1 else "with_refs_many",
                                     {"label": label, "refs": listed}, cap=False)
        tag = self.bank.expand(reg, "label_wrap", {"label": label}, cap=False)
        cut = text.rfind(".")
        return text[:cut] + " " + tag + text[cut:] if cut != -1 else text + " " + tag

    def _check_pre(self, x: str, covered: set[str], with_: set[str], collapsed: list[str] = ()) -> None:
        """Предусловие storylet: все опоры узла (и свёрнутых в него узлов) уже в тексте."""
        avail = covered | with_
        for y in [x, *collapsed]:
            missing = [d for d in self.g.nodes[y].dep_ids if d not in avail]
            if missing:
                raise RuntimeError(f"предусловие нарушено: {y} опирается на ещё не введённые {missing}")


def sentences_to_json(sentences: list[Sentence]) -> list[dict]:
    return [asdict(s) for s in sentences]
