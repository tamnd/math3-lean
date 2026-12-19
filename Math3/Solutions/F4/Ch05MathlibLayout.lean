/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Ring
import Math3.Exercises.F4.Ch05MathlibLayout

/-!
# F4 Formal Mathematics, Chapter 5: solutions

The solutions of the Lean exercises of Chapter 5 of F4 Formal Mathematics, stated in
`Math3.Exercises.F4.Ch05MathlibLayout`. Each proof here is complete.
-/

namespace Math3.Solutions.F4

open Math3.Exercises.F4

/-- Solution of the exercise `exr:mlib-guess-ten`. The names are `add_comm`, `mul_assoc` (read
from right to left), `add_zero`, `mul_zero`, `sub_self`, `lt_trans`, `le_antisymm`, `abs_nonneg`,
`add_pos` and `lt_irrefl`. -/
@[book "exr:mlib-guess-ten"]
theorem mlibGuessTen : MlibGuessTen :=
  fun a b c => ⟨add_comm a b, (mul_assoc a b c).symm, add_zero a, mul_zero a, sub_self a,
    lt_trans, le_antisymm, abs_nonneg a, add_pos, lt_irrefl a⟩

/-- Solution of the exercise `exr:mlib-dot-read`. The five terms are `le_trans h h'`,
`le_antisymm h`, `Nat.Prime.two_le hp`, `Nat.Prime.pos hp` and `Nat.succ p`. -/
@[book "exr:mlib-dot-read"]
theorem mlibDotRead : MlibDotRead :=
  fun _ _ _ _ h h' hp => ⟨h.trans h', h.antisymm, hp.two_le, hp.pos, rfl⟩

/-- Solution of the exercise `exr:mlib-names-to-statements`, with the five theorems. -/
@[book "exr:mlib-names-to-statements"]
theorem mlibNamesToStatements : MlibNamesToStatements :=
  ⟨mul_self_nonneg, fun _ _ => Nat.lt_succ_iff, neg_add_cancel, abs_sub_comm,
    fun _ _ => Nat.le_of_lt_succ⟩

/-- Solution of the exercise `exr:mlib-namespace-file`, by induction on `n`. -/
@[book "exr:mlib-namespace-file"]
theorem mlibNamespaceFile : MlibNamespaceFile := by
  intro oddSum h0 hs n
  induction n with
  | zero => rw [h0, Nat.zero_pow two_pos]
  | succ k ih =>
    rw [hs, ih]
    ring

/-- Solution of the exercise `exr:mlib-section-variables`, with `min_le_left`, `min_comm` and
`max_le_iff`. -/
@[book "exr:mlib-section-variables"]
theorem mlibSectionVariables : MlibSectionVariables :=
  fun _ _ a b _ => ⟨min_le_left a b, min_comm a b, max_le_iff⟩

/-- Solution of the exercise `exr:mlib-lint-repair`. The repaired file drops the argument `m` and
the hypothesis `1 ≤ n`, and states the `simp` lemma with `n` in place of `n + 0`. -/
@[book "exr:mlib-lint-repair"]
theorem mlibLintRepair : MlibLintRepair :=
  ⟨fun _ h => Nat.mul_pos h h, fun _ => rfl, fun n => Nat.le_mul_self n⟩

/-- Solution of the exercise `exr:mlib-rename`. The names of Mathlib are `mul_pos`,
`mul_self_nonneg`, `le_of_lt`, `two_mul` (read from right to left) and `Nat.Prime.two_le`. -/
@[book "exr:mlib-rename"]
theorem mlibRename : MlibRename :=
  ⟨fun _ _ => mul_pos, mul_self_nonneg, fun _ _ => le_of_lt, fun n => (two_mul n).symm,
    fun _ hp => hp.two_le⟩

end Math3.Solutions.F4
