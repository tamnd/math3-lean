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
# C3 Numerical Linear Algebra, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of C3 Numerical Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.C3.Ch05SingularValueDecomposition`.
-/

namespace Math3.Exercises.C3

/-- **Exercise (a Gram matrix).** In Lean with Mathlib, prove that for $A$ with rows $(3, 0)$
and $(4, 5)$ the matrix $A^{\mathsf T} A$ has rows $(25, 20)$ and $(20, 25)$ and determinant 225.
The lemmas `Matrix.mul_fin_two` and `Matrix.det_fin_two_of` write the product and the determinant
entry by entry, and `norm_num` does the rest. -/
@[book "exr:svdc-lean"]
def SvdcLean : Prop :=
  !![(3 : ℝ), 4; 0, 5] * !![(3 : ℝ), 0; 4, 5] = !![25, 20; 20, 25] ∧
    (!![(25 : ℝ), 20; 20, 25]).det = 225

/-- Replace `sorry` by your proof. -/
theorem svdcLean : SvdcLean := by
  sorry

end Math3.Exercises.C3
