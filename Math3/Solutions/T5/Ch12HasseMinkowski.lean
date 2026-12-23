/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.T5.Ch12HasseMinkowski

/-!
# T5 Local Fields, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of T5 Local Fields, stated in
`Math3.Exercises.T5.Ch12HasseMinkowski`. The proof here is complete.
-/

namespace Math3.Solutions.T5

open Math3.Exercises.T5

/-- Solution of the exercise `exr:lhmk-lean`.
Modulo 3 the squares are 0 and 1, so `3` divides `x` and `y`. Then `3` divides `z`, and
`x / 3`, `y / 3`, `z / 3` is a solution with a smaller `|z|`. By strong induction on `|z|` only
`z = 0` remains, and then `x = y = 0`. -/
@[book "exr:lhmk-lean"]
theorem lhmkLean : LhmkLean := by
  delta LhmkLean
  suffices H : ∀ n : ℕ, ∀ x y z : ℤ, z.natAbs = n → x ^ 2 + y ^ 2 = 3 * z ^ 2 →
      x = 0 ∧ y = 0 ∧ z = 0 from fun x y z h => H _ x y z rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z hn h
  by_cases hz : z = 0
  · subst hz
    have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨pow_eq_zero_iff two_ne_zero |>.mp hx, pow_eq_zero_iff two_ne_zero |>.mp hy, rfl⟩
  have key : ∀ u v : ZMod 3, u ^ 2 + v ^ 2 = 0 → u = 0 ∧ v = 0 := by decide
  have h3 := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h3
  rw [show (3 : ZMod 3) = 0 from rfl, zero_mul] at h3
  obtain ⟨hx3, hy3⟩ := key _ _ h3
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hx3
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).mp hy3
  push_cast at ha hb
  subst ha hb
  have hz2 : z ^ 2 = 3 * (a ^ 2 + b ^ 2) := by linarith
  have hz3 := congrArg (Int.cast : ℤ → ZMod 3) hz2
  push_cast at hz3
  rw [show (3 : ZMod 3) = 0 from rfl, zero_mul] at hz3
  obtain ⟨hz0, -⟩ := key _ 0 (by rw [hz3]; simp)
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mp hz0
  push_cast at hc
  subst hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hz (mul_zero _)
  have hab : a ^ 2 + b ^ 2 = 3 * c ^ 2 := by linarith
  have h3abs : (3 * c).natAbs = 3 * c.natAbs := by rw [Int.natAbs_mul]; rfl
  have hlt : c.natAbs < n := by
    rw [← hn, h3abs]
    have := Int.natAbs_pos.mpr hc0
    omega
  obtain ⟨-, -, hc⟩ := ih _ hlt a b c rfl hab
  exact (hc0 hc).elim

end Math3.Solutions.T5
