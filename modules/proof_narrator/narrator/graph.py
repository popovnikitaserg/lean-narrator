"""Фабула: граф доказательства и его проверка.

Граф хранится в JSON (формат согласуется с выводом lean2graph). Здесь только загрузка,
проверка корректности и вспомогательные операции: предки узла, топологический порядок.
"""
from __future__ import annotations

import json
from dataclasses import dataclass, field
from pathlib import Path

KINDS = {"object", "definition", "lemma", "step", "mathlib", "theorem"}
ROLES = {"main", "aux"}


@dataclass
class Node:
    id: str
    lean: str
    kind: str
    role: str
    chain: str
    function: str
    deps: list[dict]
    texts: dict[str, str]
    index: int = 0
    domains: dict[str, float] = field(default_factory=dict)  # профиль областей математики
    member_of: list[str] | None = None  # макрокуски, на которые работает узел (нечёткое членство)

    def __post_init__(self):
        if not self.member_of:
            self.member_of = [self.chain]

    @property
    def dep_ids(self) -> list[str]:
        return [d["id"] for d in self.deps]

    @property
    def level(self) -> str:
        """Уровень организации: теоремы (готовые блоки) или утверждения и сущности внутри них."""
        return "theorem" if self.kind in ("lemma", "theorem", "mathlib") else "entity"


@dataclass
class ProofGraph:
    theorem: str
    chains: list[dict]
    nodes: dict[str, Node] = field(default_factory=dict)

    @classmethod
    def load(cls, path: str | Path) -> "ProofGraph":
        return cls.from_dict(json.loads(Path(path).read_text(encoding="utf-8")))

    @classmethod
    def from_dict(cls, raw: dict) -> "ProofGraph":
        g = cls(theorem=raw["theorem"], chains=raw["chains"])
        for i, n in enumerate(raw["nodes"]):
            n = {k: v for k, v in n.items() if k in Node.__dataclass_fields__}
            if n["id"] in g.nodes:
                raise ValueError(f"повторяющийся id узла: {n['id']}")
            g.nodes[n["id"]] = Node(index=i, **n)
        g.validate()
        return g

    # --- проверки -------------------------------------------------------
    def validate(self) -> None:
        chain_ids = {c["id"] for c in self.chains}
        for n in self.nodes.values():
            if n.kind not in KINDS:
                raise ValueError(f"{n.id}: неизвестный тип узла {n.kind!r}")
            if n.role not in ROLES:
                raise ValueError(f"{n.id}: неизвестная роль {n.role!r}")
            for c in n.member_of:
                if c not in chain_ids:
                    raise ValueError(f"{n.id}: неизвестная линия {c!r}")
            for d in n.dep_ids:
                if d not in self.nodes:
                    raise ValueError(f"{n.id}: зависимость от несуществующего узла {d!r}")
        self.topological_order()  # бросит исключение, если есть цикл
        if not self.goals:
            raise ValueError("в графе нет ни одной итоговой теоремы (kind=theorem)")

    # --- операции -------------------------------------------------------
    @property
    def goals(self) -> list[Node]:
        return [n for n in self.nodes.values() if n.kind == "theorem"]

    @property
    def goal(self) -> Node:
        """Единственная итоговая теорема (в режиме одной теоремы)."""
        return self.goals[0]

    def chain_rank(self, chain: str) -> int:
        return [c["id"] for c in self.chains].index(chain)

    def chain_title(self, chain: str, register: str) -> str:
        c = next(c for c in self.chains if c["id"] == chain)
        return c["titles"][register]

    def ancestors(self, node_id: str) -> set[str]:
        seen: set[str] = set()
        stack = list(self.nodes[node_id].dep_ids)
        while stack:
            x = stack.pop()
            if x not in seen:
                seen.add(x)
                stack.extend(self.nodes[x].dep_ids)
        return seen

    def topological_order(self) -> list[str]:
        indeg = {i: len(n.dep_ids) for i, n in self.nodes.items()}
        children: dict[str, list[str]] = {i: [] for i in self.nodes}
        for n in self.nodes.values():
            for d in n.dep_ids:
                children[d].append(n.id)
        ready = sorted((i for i, k in indeg.items() if k == 0), key=lambda i: self.nodes[i].index)
        out = []
        while ready:
            x = ready.pop(0)
            out.append(x)
            for c in children[x]:
                indeg[c] -= 1
                if indeg[c] == 0:
                    ready.append(c)
            ready.sort(key=lambda i: self.nodes[i].index)
        if len(out) != len(self.nodes):
            raise ValueError("граф содержит цикл")
        return out

    def children(self) -> dict[str, list[str]]:
        ch: dict[str, list[str]] = {i: [] for i in self.nodes}
        for n in self.nodes.values():
            for d in n.dep_ids:
                ch[d].append(n.id)
        return ch
