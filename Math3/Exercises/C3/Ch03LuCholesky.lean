/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.Field.Rat
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of C3 Numerical Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.C3.Ch03LuCholesky`.
-/

namespace Math3.Exercises.C3

/-- **Exercise (LU factors in Lean).** Check the factors of the matrix with rows $(4, 3)$ and
$(6, 3)$ in Lean over $\mathbb{Q}$. The first statement is the factorization without pivoting,
and the second is the factorization with the row exchange of partial pivoting. -/
@[book "exr:luc-lean-lu"]
def LucLeanLu : Prop :=
  !![(4 : ℚ), 3; 6, 3] = !![(1 : ℚ), 0; 3 / 2, 1] * !![(4 : ℚ), 3; 0, -3 / 2] ∧
    !![(0 : ℚ), 1; 1, 0] * !![(4 : ℚ), 3; 6, 3] = !![(1 : ℚ), 0; 2 / 3, 1] * !![(6 : ℚ), 3; 0, 1]

/-- Replace `sorry` by your proof. -/
theorem lucLeanLu : LucLeanLu := by
  sorry

end Math3.Exercises.C3
