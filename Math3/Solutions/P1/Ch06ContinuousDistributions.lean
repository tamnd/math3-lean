/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.P1.Ch06ContinuousDistributions

/-!
# P1 Probability, Chapter 6: solutions

The solutions of the Lean exercises of Chapter 6 of P1 Probability. Each proof here is complete.
-/

open MeasureTheory ProbabilityTheory

namespace Math3.Solutions.P1

/-- Solution of the exercise `exr:cl-lean-normal-integrates`. The theorem
`ProbabilityTheory.integral_gaussianPDFReal_eq_one` of Mathlib is the statement. The hypothesis
`v ≠ 0` is needed since for `v = 0` the function `gaussianPDFReal μ 0` is `0`, with integral
`0`. -/
@[book "exr:cl-lean-normal-integrates"]
theorem clLeanNormalIntegrates : Math3.Exercises.P1.ClLeanNormalIntegrates :=
  fun μ _ hv => integral_gaussianPDFReal_eq_one μ hv

end Math3.Solutions.P1
