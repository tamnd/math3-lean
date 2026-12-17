/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Math3.Core

/-!
# A2 Advanced Linear Algebra, Chapter 5: exercises

The Lean form of the exercises of Chapter 5 of A2 Advanced Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.A2.Ch05Polynomials`.
-/

namespace Math3.Exercises.A2

/-- **Exercise (Cayley-Hamilton in Lean).** In Lean with Mathlib, the Cayley-Hamilton theorem
for a square matrix `M` over a commutative ring is `Matrix.aeval_self_charpoly M`, which says
that `aeval M M.charpoly = 0`. Use it to show that each `2 × 2` matrix `A` over `ℚ` satisfies
`A^2 - (tr A) A + (det A) I = 0`. The lemma `Matrix.charpoly_fin_two` gives the characteristic
polynomial of a `2 × 2` matrix. -/
@[book "exr:minp-lean"]
def MinpLean : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) ℚ,
    A ^ 2 - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) ℚ) = 0

/-- Replace `sorry` by your proof. -/
theorem minpLean : MinpLean := by
  sorry

end Math3.Exercises.A2
