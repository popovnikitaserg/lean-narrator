"""Программные макрокуски: группировка итоговых теорем файла в смысловые блоки.

Уровни организации доказательства:
  1. утверждения и сущности (шаги, определения, переменные);
  2. теоремы и леммы — готовые блоки, на которые ссылаются;
  3. макрокуски — группы теорем, работающих на одну цель (этот модуль).

Отношение между уровнями не 1 к 1: одна лемма может работать на несколько кусков.
Поэтому принадлежность нечёткая: у каждого узла есть список кусков member_of, а «дом»
(где он излагается впервые) выбирается при изложении — первый по порядку кусок из списка.

Алгоритм (агломеративная кластеризация итоговых теорем, средняя связь):
  * A(g) — опоры теоремы g внутри проекта (леммы и определения), без вездесущих узлов,
    на которые опирается половина теорем и больше (они уходят в общую основу «setup»);
  * D(g) — профиль областей математики по модулям Mathlib, которые использует A(g) ∪ {g};
  * сходство sim(g, h) = ½·Jaccard(A(g), A(h)) + ½·cos(D(g), D(h));
  * куски сливаются, пока среднее сходство лучшей пары не ниже порога.
"""
from __future__ import annotations

import math

THRESHOLD = 0.4
UBIQUITY = 0.5
GENERIC_TITLES = {"kid": "Часть {i}", "plain": "Часть {i}: {domain}", "formal": "§{i}. {domain}"}


def _norm(p: dict[str, float]) -> dict[str, float]:
    s = sum(p.values())
    return {k: v / s for k, v in p.items()} if s else {}


def _cos(a: dict, b: dict) -> float:
    num = sum(a[k] * b.get(k, 0) for k in a)
    den = math.sqrt(sum(v * v for v in a.values())) * math.sqrt(sum(v * v for v in b.values()))
    return num / den if den else 0.0


def _jaccard(a: set, b: set) -> float:
    return len(a & b) / len(a | b) if a | b else 0.0


def cluster_results(nodes: dict[str, dict], overlay: dict, threshold: float = THRESHOLD):
    """Назначает узлам chain (дом по умолчанию) и member_of; возвращает (chains, titles, отчёт)."""
    goals = sorted((i for i, n in nodes.items() if n["kind"] == "theorem"),
                   key=lambda i: (nodes[i]["line"] or 0, i))
    own = {i for i, n in nodes.items() if n["kind"] in ("lemma", "definition", "theorem")}

    def ancestors(i: str) -> set[str]:
        seen, stack = set(), [d["id"] for d in nodes[i]["deps"]]
        while stack:
            x = stack.pop()
            if x not in seen:
                seen.add(x)
                stack.extend(d["id"] for d in nodes[x]["deps"])
        return seen

    anc = {g: ancestors(g) & own for g in goals}
    uses = {x: sum(x in anc[g] for g in goals) for x in own}
    cutoff = max(2, math.ceil(UBIQUITY * len(goals)))
    ubiquitous = {x for x, k in uses.items() if k >= cutoff}
    A = {g: (anc[g] - ubiquitous) | {g} for g in goals}

    def profile(ids) -> dict[str, float]:
        p: dict[str, float] = {}
        for x in ids:
            for k, v in nodes[x].get("domains", {}).items():
                p[k] = p.get(k, 0) + v
        return _norm(p)

    D = {g: profile(A[g]) for g in goals}
    sim = {(g, h): 0.5 * _jaccard(A[g], A[h]) + 0.5 * _cos(D[g], D[h]) for g in goals for h in goals}

    clusters = [[g] for g in goals]
    merges = []
    while len(clusters) > 1:
        best, pair = -1.0, None
        for i in range(len(clusters)):
            for j in range(i + 1, len(clusters)):
                s = sum(sim[g, h] for g in clusters[i] for h in clusters[j]) / (len(clusters[i]) * len(clusters[j]))
                if s > best:
                    best, pair = s, (i, j)
        if best < threshold:
            break
        i, j = pair
        merges.append({"merged": [list(clusters[i]), list(clusters[j])], "similarity": round(best, 3)})
        clusters[i] = clusters[i] + clusters[j]
        del clusters[j]
    clusters.sort(key=lambda c: min(nodes[g]["line"] or 0 for g in c))

    chunk_ids = [f"chunk:{c[0]}" for c in clusters]
    members: dict[str, list[str]] = {}
    for cid, c in zip(chunk_ids, clusters):
        for g in c:
            for x in A[g]:
                members.setdefault(x, [])
                if cid not in members[x]:
                    members[x].append(cid)

    for i, n in nodes.items():
        if i in ubiquitous or n["kind"] == "object":
            n["chain"], n["member_of"] = "setup", ["setup"]
        elif i in members:
            n["member_of"] = members[i]
            n["chain"] = members[i][0]
    # внешние факты и прочее — в кусок первого зависимого
    dependents: dict[str, list[str]] = {i: [] for i in nodes}
    for n in nodes.values():
        for d in n["deps"]:
            dependents[d["id"]].append(n["id"])
    for i, n in sorted(nodes.items(), key=lambda kv: (kv[1]["line"] or 0)):
        if "chain" not in n:
            homes = [nodes[u].get("chain") for u in dependents[i] if nodes[u].get("chain")]
            n["chain"] = homes[0] if homes else "setup"
            n["member_of"] = sorted(set(homes)) or [n["chain"]]

    titles = {}
    for k, (cid, c) in enumerate(zip(chunk_ids, clusters), start=1):
        given = next((overlay.get("chains", {}).get(g) for g in c if g in overlay.get("chains", {})), None)
        dom = max(profile(c + [x for x, m in members.items() if m == [cid]]).items(),
                  key=lambda kv: kv[1], default=("основные свойства", 0))[0]
        titles[cid] = given or {r: t.format(i=k, domain=dom) for r, t in GENERIC_TITLES.items()}

    chains = ["setup"] + chunk_ids
    report = {
        "threshold": threshold,
        "ubiquitous": sorted(ubiquitous),
        "chunks": [{"id": cid, "results": c,
                    "own": sorted(x for x, m in members.items() if m == [cid] and x not in c),
                    "profile": {k: round(v, 2) for k, v in profile(c + [x for x, m in members.items() if m == [cid]]).items()}}
                   for cid, c in zip(chunk_ids, clusters)],
        "shared": {x: m for x, m in members.items() if len(m) > 1},
        "merges": merges,
    }
    return chains, titles, report


# --- порядок кусков для конкретного читателя ---------------------------------

def familiarity(profile: dict[str, float], known: dict[str, float]) -> float:
    """Доля профиля куска, приходящаяся на знакомые читателю области (с весом знакомства)."""
    return sum(w * known.get(dom, 0.0) for dom, w in profile.items())


def order_chunks(chain_deps: dict[str, set[str]], profiles: dict[str, dict], rank: dict[str, int],
                 known: dict[str, float], learn_rate: float = 0.5, *,
                 fallback_rank: dict[str, int] | None = None):
    """Топологический порядок кусков: из доступных — самый знакомый читателю.

    После каждого куска его области становятся частично знакомыми (learn_rate): следующий
    кусок той же области читается «по аналогии». Возвращает (порядок, журнал решений).
    """
    known = dict(known)
    done: list[str] = []
    log = []
    left = set(chain_deps)
    while left:
        ready = [c for c in left if chain_deps[c].isdisjoint(left)]
        if ready:
            c = min(ready, key=lambda c: (-familiarity(profiles.get(c, {}), known), rank[c]))
        elif fallback_rank is not None:
            # A cycle between groups need not be a cycle between proof steps.
            c = min(left, key=lambda c: (fallback_rank[c], rank[c]))
        else:
            raise RuntimeError(f"цикл между кусками: {sorted(left)}")
        log.append({"chunk": c, "familiarity": round(familiarity(profiles.get(c, {}), known), 2),
                    "known_domains": {k: round(v, 2) for k, v in known.items() if v},
                    "interleaved": not ready})
        done.append(c)
        left.remove(c)
        for dom, w in profiles.get(c, {}).items():
            known[dom] = min(1.0, known.get(dom, 0.0) + learn_rate * w)
    return done, log
