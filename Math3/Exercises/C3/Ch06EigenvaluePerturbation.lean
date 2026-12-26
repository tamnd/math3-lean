/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of C3 Numerical Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.C3.Ch06EigenvaluePerturbation`.
-/

namespace Math3.Exercises.C3

/-- **Exercise (a diagonally dominant matrix).** The matrix with rows $(4, 1)$ and $(2, 5)$ is
strictly diagonally dominant. Prove in Lean that it is nonsingular, using
`det_ne_zero_of_sum_row_lt_diag`. -/
@[book "exr:ept-lean"]
def EptLean : Prop :=
  (!![(4 : ℝ), 1; 2, 5]).det ≠ 0

/-- Replace `sorry` by your proof. -/
theorem eptLean : EptLean := by
  sorry

end Math3.Exercises.C3
