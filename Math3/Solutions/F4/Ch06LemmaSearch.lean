/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Linarith
import Math3.Exercises.F4.Ch06LemmaSearch

/-!
# F4 Formal Mathematics, Chapter 6: solutions

The solutions of the Lean exercises of Chapter 6 of F4 Formal Mathematics, stated in
`Math3.Exercises.F4.Ch06LemmaSearch`. Each proof here is complete.
-/

namespace Math3.Solutions.F4

open Math3.Exercises.F4

/-- Solution of the exercise `exr:srch-exact-ten`, with the lemmas that `exact?` finds. -/
@[book "exr:srch-exact-ten"]
theorem srchExactTen : SrchExactTen :=
  ⟨abs_mul, le_abs_self, Real.exp_pos, fun _ _ h => Real.exp_lt_exp.mpr h, Real.sqrt_nonneg,
    Real.log_one, lt_add_one, Nat.gcd_dvd_left, fun _ _ h => Finset.card_le_card h,
    fun _ _ => min_le_left _ _⟩

/-- Solution of the exercise `exr:srch-guess-family`. The names are `Real.add_one_lt_exp`,
`Real.exp_pos`, `Real.exp_le_exp` and `Real.exp_lt_exp`. -/
@[book "exr:srch-guess-family"]
theorem srchGuessFamily : SrchGuessFamily :=
  ⟨fun _ h => Real.add_one_lt_exp h, Real.exp_pos, fun _ _ => Real.exp_le_exp,
    fun _ _ => Real.exp_lt_exp⟩

/-- Solution of the exercise `exr:srch-rw-choose`, with the general law `mul_comm` in place of
the law for normed rings that `rw?` suggests. -/
@[book "exr:srch-rw-choose"]
theorem srchRwChoose : SrchRwChoose := by
  intro a b c
  rw [mul_comm]

/-- Solution of the exercise `exr:srch-f1-steps`. The second goal needs one step of arithmetic
after `Nat.factorial_pos`. -/
@[book "exr:srch-f1-steps"]
theorem srchF1Steps : SrchF1Steps :=
  ⟨Nat.factorial_pos, fun n => by have := Nat.factorial_pos n; omega,
    fun _ h => Nat.minFac_prime h, Nat.minFac_dvd, fun _ _ hp h => Nat.dvd_factorial hp h⟩

/-- In a strictly ordered commutative ring, `x ^ 2 + x + 1` is positive. The sum of squares is
`2 * (x ^ 2 + x + 1) = (x + 1) ^ 2 + x ^ 2 + 1`. -/
theorem sq_add_self_add_one_pos {α : Type*} [CommRing α] [LinearOrder α]
    [IsStrictOrderedRing α] (x : α) : 0 < x ^ 2 + x + 1 := by
  nlinarith [sq_nonneg (x + 1), sq_nonneg x]

/-- Solution of the exercise `exr:srch-missing-style`, with `sq_add_self_add_one_pos`. -/
@[book "exr:srch-missing-style"]
theorem srchMissingStyle : SrchMissingStyle :=
  ⟨sq_add_self_add_one_pos, fun _ _ _ _ x => sq_add_self_add_one_pos x⟩

/-- Solution of the exercise `exr:srch-apply-read`, with the suggestion `Nat.add_lt_add_right`,
which leaves the true goal `a ^ 2 < b ^ 2`. -/
@[book "exr:srch-apply-read"]
theorem srchApplyRead : SrchApplyRead :=
  fun _ _ h => Nat.add_lt_add_right (Nat.pow_lt_pow_left h two_ne_zero) 1

/-- Solution of the exercise `exr:srch-worked-exp`, with `Real.log_lt_iff_lt_exp`, which states
`log a < b ↔ a < exp b` for `0 < a`. -/
@[book "exr:srch-worked-exp"]
theorem srchWorkedExp : SrchWorkedExp := by
  intro x hx h0
  have h1 : 0 < 1 + x := by linarith
  have h := Real.add_one_lt_exp h0
  exact (Real.log_lt_iff_lt_exp h1).mpr (by linarith)

/-- Solution of the exercise `exr:srch-words-translate`. The names are
`Function.Injective.comp`, `Nat.Prime.dvd_mul`, `Real.sqrt_sq_eq_abs` and
`Continuous.fun_add`. -/
@[book "exr:srch-words-translate"]
theorem srchWordsTranslate : SrchWordsTranslate :=
  ⟨fun _ _ _ _ _ hf hg => Function.Injective.comp hf hg, fun _ _ _ hp => Nat.Prime.dvd_mul hp,
    Real.sqrt_sq_eq_abs, fun _ _ hf hg => Continuous.fun_add hf hg⟩

/-- Solution of the exercise `exr:srch-a1-fact`, with `LinearMap.injective_iff_surjective`. -/
@[book "exr:srch-a1-fact"]
theorem srchA1Fact : SrchA1Fact :=
  fun _ _ _ _ _ _ _ => LinearMap.injective_iff_surjective

/-- Solution of the exercise `exr:srch-time-imports`, with the three lemmas that the timed
searches find. -/
@[book "exr:srch-time-imports"]
theorem srchTimeImports : SrchTimeImports :=
  ⟨fun _ _ c h => Nat.add_le_add_right h c, fun _ _ h => Nat.le_of_lt h, Nat.add_comm⟩

/-- In a strictly ordered commutative ring, `2 * a * b ≤ a ^ 2 + b ^ 2`, from `(a - b) ^ 2 ≥ 0`.
Mathlib has the lemma as `two_mul_le_add_sq`, with weaker classes. -/
theorem two_mul_le_add_sq' {α : Type*} [CommRing α] [LinearOrder α]
    [IsStrictOrderedRing α] (a b : α) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Solution of the exercise `exr:srch-generalize`, with `two_mul_le_add_sq` of Mathlib for the
real numbers and `two_mul_le_add_sq'` for each strictly ordered commutative ring. -/
@[book "exr:srch-generalize"]
theorem srchGeneralize : SrchGeneralize :=
  ⟨two_mul_le_add_sq, fun _ _ _ _ a b => two_mul_le_add_sq' a b⟩

end Math3.Solutions.F4
