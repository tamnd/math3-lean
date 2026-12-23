/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Math3.Core

/-!
# C6 Signal Processing, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of C6 Signal Processing. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C6.Ch09Sparse`.
-/

namespace Math3.Exercises.C6

/-- **Exercise (a sum and its squares, in Lean).** Prove in Lean that
`(∑ i, x i)^2 ≤ n ∑ i, (x i)^2` for real numbers `x 1, …, x n`. Where does the chapter use the
inequality? -/
@[book "exr:sprs-lean"]
def SprsLean : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ), (∑ i, x i) ^ 2 ≤ n * ∑ i, x i ^ 2

/-- Replace `sorry` by your proof. -/
theorem sprsLean : SprsLean := by
  sorry

end Math3.Exercises.C6
