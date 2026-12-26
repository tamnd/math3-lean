/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of C3 Numerical Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.C3.Ch01NormsConditioning`.
-/

namespace Math3.Exercises.C3

/-- The Hilbert matrix `H₂` of order 2 over `ℚ`. -/
def condH2 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1/2; 1/2, 1/3]

/-- The inverse `K₂` of `H₂`. -/
def condK2 : Matrix (Fin 2) (Fin 2) ℚ := !![4, -6; -6, 12]

/-- **Exercise (the Hilbert matrix of order 2 in Lean).** Check the inverse and the condition
number of `H₂` in Lean over $\mathbb Q$. First show $K_2 H_2 = I$ entry by entry, then deduce
$H_2^{-1} = K_2$ with `Matrix.inv_eq_left_inv`. The last statement is the product of the
largest row sums of $|H_2|$ and $|K_2|$. -/
@[book "exr:cond-lean-hilbert"]
def CondLeanHilbert : Prop :=
  condK2 * condH2 = 1 ∧ condH2⁻¹ = condK2 ∧
    max (|(1 : ℚ)| + |1/2|) (|(1/2 : ℚ)| + |1/3|) * max (|(4 : ℚ)| + |-6|) (|(-6 : ℚ)| + |12|) = 27

/-- Replace `sorry` by your proof. -/
theorem condLeanHilbert : CondLeanHilbert := by
  sorry

end Math3.Exercises.C3
