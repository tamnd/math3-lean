/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C3.Ch09ClassicalIteration

/-!
# C3 Numerical Linear Algebra, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of C3 Numerical Linear Algebra, stated in
`Math3.Exercises.C3.Ch09ClassicalIteration`. The proof here is complete.
-/

namespace Math3.Solutions.C3

open Math3.Exercises.C3

/-- Solution of the exercise `exr:cit-lean-omega`.
Bound `√(1 - ρ²)` between 0 and 1 and clear the denominator. The lower bound uses
`√(1 - ρ²) ≤ 1`, and the strict upper bound uses `√(1 - ρ²) > 0`, which needs `ρ < 1`. -/
@[book "exr:cit-lean-omega"]
theorem citLeanOmega : CitLeanOmega := by
  delta CitLeanOmega
  intro ρ h0 h1
  have hpos : 0 < 1 - ρ ^ 2 := by nlinarith
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr hpos
  have hle : √(1 - ρ ^ 2) ≤ 1 := by
    calc √(1 - ρ ^ 2) ≤ √1 := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 := Real.sqrt_one
  constructor
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

end Math3.Solutions.C3
