/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Math3.Core

/-!
# C4 Optimization, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of C4 Optimization. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C4.Ch11StochasticGradient`.
-/

namespace Math3.Exercises.C4

/-- **Exercise (the mean of the stochastic gradients in Lean).**
The mean of the stochastic gradients is the sum of
the gradients, each with the weight `1/n`. Prove it in Lean with `Finset.mul_sum`. -/
@[book "exr:sgd-lean-mean"]
def SgdLeanMean : Prop :=
  ∀ (n : ℕ) (g : Fin n → ℝ), (1 / (n : ℝ)) * ∑ i, g i = ∑ i, (1 / (n : ℝ)) * g i

/-- Replace `sorry` by your proof. -/
theorem sgdLeanMean : SgdLeanMean := by
  sorry

end Math3.Exercises.C4
