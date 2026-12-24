# Golden / baseline notes (OAI.TotientFibers.logarithmic_count_bound)

Verified against `workspaces/.../input/finite_fiber.lean` (the 15 [`OAI.TotientFibers`] source shipped with the workspace).

## Source-level expectations

- Theorem statement (source lines 128-129):
  `theorem logarithmic_count_bound {t a : ℕ} (ht : 5 ≤ t) (ha : a ≤ t) :`
  `(Nat.log 2 ((t ^ a) ^ (t ^ 2)) + 1) ^ t ≤ t ^ (t ^ 2)`
  → two `variable` claims (`t`, `a`), two `assumption` claims (`5 ≤ t`, `a ≤ t`) and one
  `final_goal` claim. Pretty-printing normalizes `(_)^(t^2)` as `t ^ t ^ 2` because Lean's
  pretty-printer omits redundant parentheses according to operator associativity; normalization
  for comparison preserves the parsed expression via `type_expr_id`.
- Claim statements (normalized whitespace):
  - `htone : 1 ≤ t`
  - `hpow : (t ^ a) ^ (t ^ 2) ≤ 2 ^ (t * (a * t ^ 2))`
  - `this : Nat.log 2 ((t ^ a) ^ (t ^ 2)) ≤ Nat.log 2 (2 ^ (t * (a * t ^ 2)))`
    (the exact type of `Nat.log_mono_right (b := 2) hpow`; `hlog` is proved by `rwa`)
  - `hlog : Nat.log 2 ((t ^ a) ^ (t ^ 2)) ≤ t * (a * t ^ 2)`
  - `hexp : Nat.log 2 ((t ^ a) ^ (t ^ 2)) ≤ t ^ 4`
  - `hbase : Nat.log 2 ((t ^ a) ^ (t ^ 2)) + 1 ≤ t ^ 5`
  - `hpos : 1 ≤ t ^ 4`
  - `htwo : 2 * t ^ 4 ≤ t * t ^ 4`
- Data flow:
  - `htone` is `have ... := by omega` (claim_introduction) with nested `automation:omega`.
    Its fragment mentions `t` as a data variable and uses assumption `5 ≤ t` (`ht`).
  - `hpow` is a `calc`; its three rows are separate claims/inferences. Row 1 names
    `Nat.pow_le_pow_left` and `Nat.lt_two_pow_self`; row 2 names `pow_mul` (`rw [← pow_mul, ← pow_mul]`).
  - `hlog` contains `this` (nested depth 2) and uses `Nat.log_mono_right`; the `rwa` step
    uses `Nat.log_pow` and concludes `hlog`.
  - `hexp` is a three-row `calc` using `hlog`, `Nat.mul_le_mul_right`, and `ring`.
  - `hbase` contains `hpos` (`one_le_pow₀`, `htone`) and `htwo` (`Nat.mul_le_mul_right`,
    nested `omega`); the parent `nlinarith` is not classified as automation.
  - The root `calc` closes `final_goal` using `hbase`.
- Reference filtering: narrative `refs` contain author-named lemmas and project declarations
  only (`Nat.log_pow`, `Nat.log_mono_right`, `Nat.pow_le_pow_left`, `Nat.lt_two_pow_self`,
  `one_le_pow₀`, `Nat.mul_le_mul_right`, `pow_mul`, ...); infrastructure (`Eq.mpr`, `HAdd`,
  `instHPow`, `Lean.Omega`) is present only in the `.full.json` profile.

## Core fixtures

- `tests/fixtures/m0_have_exact/Main.lean` contains (a)-(k) plus (m)-(u) and the v3 cases
  (transitive sorry, native_decide, first/try rollback, nested have, rw/rwa, dot notation,
  rintro/obtain, constructor branches, term-mode inner `by`, variable sections).
- `shifted.eq_1` folds into `shifted`; its raw declaration remains in SQLite with
  `folded_into = 'shifted'` and its statement is kept in the parent's `aux_claims`.
- `rw_chain_example` has exactly one `rewrite` inference with two rewrite entries and
  narrative reference to `Nat.zero_add` (`authored`).
- `nested_have_example` has `contains` from the outer `have` to its nested steps, with
  `hierarchy_origin = "lean_infotree"` and increasing depth.
- `cases_example` / `branch_have_example` have `scope_id` values `root/case:inl` and
  `root/case:inr`; branch hypotheses stay outside sibling scopes.
