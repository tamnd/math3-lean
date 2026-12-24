/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Real.Sqrt
import Math3.Core

/-!
# C4 Optimization, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of C4 Optimization. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C4.Ch07Acceleration`.
-/

namespace Math3.Exercises.C4

/-- **Exercise (the sequence of Nesterov's method in Lean).** The step
`t ↦ (1 + √(1 + 4t²)) / 2` of the accelerated gradient method satisfies the identity
`t_{k+1}² - t_{k+1} = t_k²`. Prove it in Lean with `Real.sq_sqrt` and `nlinarith`. -/
@[book "exr:nest-lean-t-sequence"]
def NestLeanTSequence : Prop :=
  ∀ t : ℝ, ((1 + Real.sqrt (1 + 4 * t ^ 2)) / 2) ^ 2 - (1 + Real.sqrt (1 + 4 * t ^ 2)) / 2 =
    t ^ 2

/-- Replace `sorry` by your proof. -/
theorem nestLeanTSequence : NestLeanTSequence := by
  sorry

end Math3.Exercises.C4
