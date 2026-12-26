/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Math3.Exercises.C3.Ch04QrLeastSquares

/-!
# C3 Numerical Linear Algebra, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of C3 Numerical Linear Algebra, stated in
`Math3.Exercises.C3.Ch04QrLeastSquares`. The proof here is complete.
-/

namespace Math3.Solutions.C3

open Math3.Exercises.C3

/-- Solution of the exercise `exr:qrl-lean-rotation`.
Membership is `A Aᵀ = I`, and each entry of the product is `c² + s² = 1` or `0`. -/
@[book "exr:qrl-lean-rotation"]
theorem qrlLeanRotation : QrlLeanRotation := by
  delta QrlLeanRotation
  intro c s h
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [h]

end Math3.Solutions.C3
