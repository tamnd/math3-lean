/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C8.Ch11PerturbationKam

/-!
# C8 Classical Mechanics, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of C8 Classical Mechanics, stated in
`Math3.Exercises.C8.Ch11PerturbationKam`. The proof here is complete.
-/

namespace Math3.Solutions.C8

open Math3.Exercises.C8

/-- Solution of the exercise `exr:kam-lean`.
The theorem in Mathlib gives integers `m` and `b` with `0 < b ≤ N` and `|b x - m| ≤ 1 / (N + 1)`. We
take `a = -m`. -/
@[book "exr:kam-lean"]
theorem kamLean : KamLean := by
  delta KamLean
  intro x N hN
  obtain ⟨m, b, hb, hbN, h⟩ := Real.exists_int_int_abs_mul_sub_le x hN
  refine ⟨-m, b, hb, hbN, ?_⟩
  have e : ((-m : ℤ) : ℝ) + b * x = b * x - m := by push_cast; ring
  rw [e]
  exact h

end Math3.Solutions.C8
