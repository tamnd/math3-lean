/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.CDF
import Math3.Core

/-!
# P1 Probability, Chapter 3: exercises

The Lean form of the exercises of Chapter 3 of P1 Probability. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.P1.Ch03RandomVariables`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace Math3.Exercises.P1

/-- **Exercise (the limits of a distribution function in Lean).** In Mathlib, a probability on `ℝ`
is a measure `μ : Measure ℝ` with the instance `IsProbabilityMeasure μ`, and `cdf μ` is its
distribution function. Prove the two statements:

1. `cdf μ x → 1` as `x → +∞` and `cdf μ x → 0` as `x → -∞`;
2. there is an `x` with `1/2 < cdf μ x`. -/
@[book "exr:rv-lean-cdf-limits"]
def RvLeanCdfLimits : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
    (Tendsto (cdf μ) atTop (𝓝 1) ∧ Tendsto (cdf μ) atBot (𝓝 0)) ∧ ∃ x : ℝ, 1 / 2 < cdf μ x

/-- Replace `sorry` by your proof. -/
theorem rvLeanCdfLimits : RvLeanCdfLimits := by
  sorry

end Math3.Exercises.P1
