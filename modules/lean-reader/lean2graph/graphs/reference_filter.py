from __future__ import annotations

import re


INFRASTRUCTURE_TARGET_ROLES = frozenset(
    {"notation_infra", "logic_infra", "automation_internal"}
)
INFRASTRUCTURE_NAME_PREFIXES = (
    "HAdd.hAdd",
    "HSub.hSub",
    "HMul.hMul",
    "HDiv.hDiv",
    "HPow.hPow",
    "HSMul.hSMul",
    "OfNat.ofNat",
    "NatCast.natCast",
    "IntCast.intCast",
    "RatCast.ratCast",
    "Neg.neg",
    "Inv.inv",
    "Div.div",
    "Pow.pow",
    "LE.le",
    "LT.lt",
    "Membership.mem",
    "Eq.mpr",
    "Eq.mp",
    "Eq.refl",
    "Eq.ndrec",
    "Eq.rec",
    "Eq.subst",
    "Eq.symm",
    "Eq.trans",
    "Eq.congrArg",
    "Eq.congr",
    "congrArg",
    "congr",
    "propext",
    "of_eq_true",
    "False.elim",
    "Ne",
    "Not",
    "rfl",
    "eq_self",
    "Exists.intro",
)
INFRASTRUCTURE_NAME_PATTERNS = (
    r"(?:^|[._])_proof_[0-9]+$",
    r"\.eq_[0-9]+$",
    r"\.(?:casesOn|rec|recOn)$",
    r"\._?(?:simp|proof)_[0-9]+$",
    r"\._native\.",
    r"\.native_decide\.",
)
_INFRASTRUCTURE_PATTERNS = tuple(
    re.compile(pattern) for pattern in INFRASTRUCTURE_NAME_PATTERNS
)

REFERENCE_FILTER = {
    "exclude_target_roles": sorted(INFRASTRUCTURE_TARGET_ROLES),
    "exclude_name_prefixes": list(INFRASTRUCTURE_NAME_PREFIXES),
    "exclude_name_patterns": list(INFRASTRUCTURE_NAME_PATTERNS),
}


def is_infrastructure_reference(name: str, target_role: str | None = None) -> bool:
    return (
        target_role in INFRASTRUCTURE_TARGET_ROLES
        or any(
            name == prefix or name.startswith(prefix + ".")
            for prefix in INFRASTRUCTURE_NAME_PREFIXES
        )
        or any(pattern.search(name) for pattern in _INFRASTRUCTURE_PATTERNS)
    )
