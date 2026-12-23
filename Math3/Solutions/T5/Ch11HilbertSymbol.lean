/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.T5.Ch11HilbertSymbol

/-!
# T5 Local Fields, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of T5 Local Fields, stated in
`Math3.Exercises.T5.Ch11HilbertSymbol`. The proof here is complete.
-/

namespace Math3.Solutions.T5

open Math3.Exercises.T5

/-- Solution of the exercise `exr:lqfm-lean-three-squares`.
Let `a` be the coordinate with the largest absolute value. If `a = 0`, all are `0`.
Otherwise the quotients `b / a` and `c / a` lie in `ℤ_[2]` and `1 + (b / a) ^ 2 + (c / a) ^ 2 = 0`.
Modulo 4 the squares are 0 and 1, so this sum is 1, 2 or 3, which is not 0. -/
@[book "exr:lqfm-lean-three-squares"]
theorem lqfmLeanThreeSquares : LqfmLeanThreeSquares := by
  delta LqfmLeanThreeSquares
  have key : ∀ a b c : ℚ_[2], a ≠ 0 → ‖b‖ ≤ ‖a‖ → ‖c‖ ≤ ‖a‖ →
      a ^ 2 + b ^ 2 + c ^ 2 = 0 → False := by
    intro a b c ha hba hca h
    have hb : ‖b / a‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr ha)).mpr hba
    have hc : ‖c / a‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr ha)).mpr hca
    have e : 1 + (b / a) ^ 2 + (c / a) ^ 2 = 0 := by
      rw [div_pow, div_pow, ← div_self (pow_ne_zero 2 ha), ← add_div, ← add_div, h, zero_div]
    let B : ℤ_[2] := ⟨b / a, hb⟩
    let C : ℤ_[2] := ⟨c / a, hc⟩
    have hBC : (1 + B ^ 2 + C ^ 2 : ℤ_[2]) = 0 := by
      apply PadicInt.ext
      simp only [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_one, PadicInt.coe_zero]
      exact e
    have h4 := congrArg (PadicInt.toZModPow (p := 2) 2) hBC
    rw [map_add, map_add, map_one, map_pow, map_pow, map_zero] at h4
    exact (by decide : ∀ u v : ZMod (2 ^ 2), 1 + u ^ 2 + v ^ 2 ≠ 0) _ _ h4
  have key' : ∀ a b c : ℚ_[2], ‖b‖ ≤ ‖a‖ → ‖c‖ ≤ ‖a‖ →
      a ^ 2 + b ^ 2 + c ^ 2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c hba hca h
    by_cases ha : a = 0
    · subst ha
      rw [norm_zero] at hba hca
      exact ⟨rfl, norm_le_zero_iff.mp hba, norm_le_zero_iff.mp hca⟩
    · exact (key a b c ha hba hca h).elim
  intro x y z h
  rcases le_total ‖y‖ ‖x‖ with h1 | h1
  · rcases le_total ‖z‖ ‖x‖ with h2 | h2
    · exact key' x y z h1 h2 h
    · obtain ⟨hz, hx, hy⟩ := key' z x y h2 (h1.trans h2) (by linear_combination h)
      exact ⟨hx, hy, hz⟩
  · rcases le_total ‖z‖ ‖y‖ with h2 | h2
    · obtain ⟨hy, hx, hz⟩ := key' y x z h1 h2 (by linear_combination h)
      exact ⟨hx, hy, hz⟩
    · obtain ⟨hz, hx, hy⟩ := key' z x y (h1.trans h2) h2 (by linear_combination h)
      exact ⟨hx, hy, hz⟩

end Math3.Solutions.T5
