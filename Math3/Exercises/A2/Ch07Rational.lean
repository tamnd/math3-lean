/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Math3.Core

/-!
# A2 Advanced Linear Algebra, Chapter 7: exercises

The Lean form of the exercises of Chapter 7 of A2 Advanced Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.A2.Ch07Rational`.
-/

namespace Math3.Exercises.A2

open Polynomial

/-- **Exercise (the companion matrix of a quadratic).** In Lean with Mathlib, prove that the
companion matrix of `x^2 + a_1 x + a_0` has this characteristic polynomial: for `a₀ a₁ : ℚ`, the
matrix `!![0, -a₀; 1, -a₁]` has `charpoly = X ^ 2 + C a₁ * X + C a₀`. Use the formula for the
characteristic polynomial of a `2 × 2` matrix. -/
@[book "exr:rcf-lean"]
def RcfLean : Prop :=
  ∀ a₀ a₁ : ℚ, (!![0, -a₀; 1, -a₁] : Matrix (Fin 2) (Fin 2) ℚ).charpoly = X ^ 2 + C a₁ * X + C a₀

/-- Replace `sorry` by your proof. -/
theorem rcfLean : RcfLean := by
  sorry

end Math3.Exercises.A2
