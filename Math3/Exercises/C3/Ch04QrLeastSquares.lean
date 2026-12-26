/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of C3 Numerical Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.C3.Ch04QrLeastSquares`.
-/

namespace Math3.Exercises.C3

/-- **Exercise (a rotation is orthogonal).** Prove in Lean that a matrix of order 2 with rows
$(c, -s)$ and $(s, c)$ and $c^{2} + s^{2} = 1$ is orthogonal. `Matrix.mem_orthogonalGroup_iff`
turns membership into $A A^{\mathsf T} = I$, and `Matrix.mul_fin_two` writes the product entry
by entry. -/
@[book "exr:qrl-lean-rotation"]
def QrlLeanRotation : Prop :=
  ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → !![c, -s; s, c] ∈ Matrix.orthogonalGroup (Fin 2) ℝ

/-- Replace `sorry` by your proof. -/
theorem qrlLeanRotation : QrlLeanRotation := by
  sorry

end Math3.Exercises.C3
