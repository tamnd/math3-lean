/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Group.Int.Even
import Math3.Core

/-!
# F1 Proofs, Chapter 3: exercises

The Lean form of the exercises of Chapter 3 of F1 Proofs. Each exercise is a `def` of type `Prop`
that carries the label of the book, and next to it a stub with `sorry` for you to fill in. The
solutions are in `Math3.Solutions.F1.Ch03Proofs`.
-/

namespace Math3.Exercises.F1

/-- **Exercise (sum of two even integers).** Show that the sum of two even integers is even. -/
@[book "exr:sum-of-two-evens"]
def SumOfTwoEvens : Prop :=
  ∀ m n : ℤ, Even m → Even n → Even (m + n)

/-- Replace `sorry` by your proof. -/
theorem sumOfTwoEvens : SumOfTwoEvens := by
  sorry

end Math3.Exercises.F1
