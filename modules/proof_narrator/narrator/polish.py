"""Необязательный шаг: LLM сглаживает язык черновика, не меняя структуры.

LLM получает размеченный черновик (метки ⟦узлы⟧ после предложений) и жёсткую инструкцию:
переписать только формулировки, метки сохранить в том же порядке, шагов не добавлять.
Результат проверяется: если метки изменились, полировка отбрасывается и остаётся черновик.

Нужны пакет `anthropic` и переменная окружения ANTHROPIC_API_KEY. Без них шаг пропускается.
"""
from __future__ import annotations

import os

from .check import check_marks_preserved

DEFAULT_MODEL = os.environ.get("NARRATOR_MODEL", "claude-sonnet-5-5")

PROMPT = """Ниже — черновик изложения математического доказательства для читателя: {audience}.
Каждое предложение заканчивается меткой вида ⟦…⟧ — это ссылка на узел графа доказательства.

Перепиши текст так, чтобы он читался естественно для этого читателя. Правила:
1. Сохрани ВСЕ метки ⟦…⟧ дословно и в том же порядке; каждая метка остаётся в конце своего предложения.
2. Не добавляй новых утверждений, шагов, примеров и формул; не удаляй утверждения.
3. Не меняй формулы и обозначения.
4. Можно менять связки, порядок слов, объединять соседние предложения без меток с соседними.
Верни только переписанный текст, без пояснений.

Черновик:
{draft}"""


def polish(draft: str, audience_title: str, model: str = DEFAULT_MODEL) -> tuple[str, str]:
    """Возвращает (текст, статус). При любой проблеме возвращает исходный черновик."""
    if not os.environ.get("ANTHROPIC_API_KEY"):
        return draft, "пропущено: нет ANTHROPIC_API_KEY"
    try:
        import anthropic
    except ImportError:
        return draft, "пропущено: не установлен пакет anthropic (pip install anthropic)"

    client = anthropic.Anthropic()
    msg = client.messages.create(
        model=model,
        max_tokens=4000,
        messages=[{"role": "user", "content": PROMPT.format(audience=audience_title, draft=draft)}],
    )
    text = "".join(b.text for b in msg.content if b.type == "text").strip()
    rep = check_marks_preserved(draft, text)
    if not rep.ok:
        return draft, "отклонено: " + "; ".join(rep.problems)
    return text, f"применено ({model})"
