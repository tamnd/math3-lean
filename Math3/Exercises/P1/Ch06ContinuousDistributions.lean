/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Math3.Core

/-!
# P1 Probability, Chapter 6: exercises

The Lean form of the exercises of Chapter 6 of P1 Probability. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.P1.Ch06ContinuousDistributions`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Math3.Exercises.P1

/-- **Exercise (the normal density in Mathlib).** Mathlib defines the normal density as
`ProbabilityTheory.gaussianPDFReal μ v`, where `v` is the variance, of type `ℝ≥0`. Complete the
proof that the normal density integrates to 1 in this form, with a theorem of Mathlib. Why does
the statement need the hypothesis `hv`? -/
@[book "exr:cl-lean-normal-integrates"]
def ClLeanNormalIntegrates : Prop :=
  ∀ (μ : ℝ) (v : ℝ≥0), v ≠ 0 → ∫ x, gaussianPDFReal μ v x = 1

/-- Replace `sorry` by your proof. -/
theorem clLeanNormalIntegrates : ClLeanNormalIntegrates := by
  sorry

end Math3.Exercises.P1
