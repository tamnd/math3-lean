/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.CDF
import Math3.Exercises.P1.Ch03RandomVariables

/-!
# P1 Probability, Chapter 3: solutions

The solutions of the Lean exercises of Chapter 3 of P1 Probability. Each proof here is complete.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace Math3.Solutions.P1

/-- Solution of the exercise `exr:rv-lean-cdf-limits`. The first statement is the pair of the
Mathlib theorems `tendsto_cdf_atTop` and `tendsto_cdf_atBot`. For the second, the points above
`1/2` form a neighbourhood of 1, so `1/2 < cdf μ x` for all large `x`, and so for some `x`. -/
@[book "exr:rv-lean-cdf-limits"]
theorem rvLeanCdfLimits : Math3.Exercises.P1.RvLeanCdfLimits := by
  intro μ _
  exact ⟨⟨tendsto_cdf_atTop μ, tendsto_cdf_atBot μ⟩,
    ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists⟩

end Math3.Solutions.P1
