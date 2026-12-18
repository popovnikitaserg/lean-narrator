"""Банк формулировок: мини-реализация грамматик в духе Tracery.

Символ #name# раскрывается в один из вариантов из банка того же регистра (рекурсивно).
Слоты {text}, {lean}, {title} подставляются после раскрытия символов.
Выбор варианта детерминирован: зависит от seed и ключа, поэтому прогон воспроизводим.
"""
from __future__ import annotations

import hashlib
import json
import random
import re
from pathlib import Path

SYMBOL = re.compile(r"#([a-z_]+)#")


class PhraseBank:
    def __init__(self, path: str | Path, seed: int = 0):
        raw = json.loads(Path(path).read_text(encoding="utf-8"))
        self.bank = {k: v for k, v in raw.items() if not k.startswith("_")}
        self.seed = seed
        self._last: dict[tuple[str, str], str] = {}  # последний выбранный шаблон символа

    def _rng(self, key: str) -> random.Random:
        h = hashlib.sha256(f"{self.seed}:{key}".encode()).hexdigest()
        return random.Random(int(h[:16], 16))

    def has(self, register: str, symbol: str) -> bool:
        return symbol in self.bank.get(register, {})

    def expand(self, register: str, symbol: str, slots: dict[str, str], key: str = "", cap: bool = True) -> str:
        rng = self._rng(f"{register}:{symbol}:{key}")
        options = self.bank[register][symbol]
        template = rng.choice(options)
        # не повторять один и тот же шаблон два раза подряд (если есть из чего выбрать)
        last = self._last.get((register, symbol))
        if template == last and len(options) > 1:
            template = options[(options.index(template) + 1) % len(options)]
        self._last[(register, symbol)] = template

        def sub(m: re.Match) -> str:
            return self.expand(register, m.group(1), slots, key + "/" + m.group(1), cap=False)

        for _ in range(10):  # ограничение глубины рекурсии
            if not SYMBOL.search(template):
                break
            template = SYMBOL.sub(sub, template)
        for name, value in slots.items():
            template = template.replace("{" + name + "}", value)
        return _capitalize(template) if cap else template


def _capitalize(s: str) -> str:
    """Заглавная буква только у русского слова: формулы вроде «q ∈ P» не трогаем."""
    s = s.lstrip()
    if s and ("а" <= s[0].lower() <= "я" or s[0].lower() == "ё"):
        return s[0].upper() + s[1:]
    return s
