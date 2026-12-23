/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Ring
import Math3.Exercises.N13.Ch03HilbertTransform

/-!
# N13 Harmonic Analysis, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of N13 Harmonic Analysis, stated in
`Math3.Exercises.N13.Ch03HilbertTransform`. The proof here is complete.
-/

namespace Math3.Solutions.N13

open Math3.Exercises.N13

/-- Solution of the exercise `exr:hht-lean`.
Put the three fractions over one denominator. With `u = x - y`, `v = y - z` and `w = z - x` the
numerator is `u v w (u + v + w)`, and `u + v + w = 0`. -/
@[book "exr:hht-lean"]
theorem hhtLean : HhtLean := by
  delta HhtLean
  intro x y z hxy hyz hzx
  have a : x - y ≠ 0 := sub_ne_zero.2 hxy
  have b : y - z ≠ 0 := sub_ne_zero.2 hyz
  have c : z - x ≠ 0 := sub_ne_zero.2 hzx
  rw [div_add_div _ _ (mul_ne_zero a b) (mul_ne_zero b c),
    div_add_div _ _ (mul_ne_zero (mul_ne_zero a b) (mul_ne_zero b c)) (mul_ne_zero c a),
    div_eq_zero_iff]
  exact Or.inl (by ring)

end Math3.Solutions.N13
