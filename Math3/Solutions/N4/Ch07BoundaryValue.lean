/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Math3.Exercises.N4.Ch07BoundaryValue

/-!
# N4 Ordinary Differential Equations, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of N4 Ordinary Differential Equations, stated in
`Math3.Exercises.N4.Ch07BoundaryValue`. The proof here is complete.
-/

namespace Math3.Solutions.N4

open Math3.Exercises.N4

/-- Solution of the exercise `exr:bvp-lean`. The two integrals are `1/16` each.
`intervalIntegral.integral_div` takes out the factor `1/2` and `integral_id` integrates `s`.
`intervalIntegral.integral_sub` splits `1 - s`, with the integrability from continuity, and
`intervalIntegral.integral_const` integrates the constant. Then `norm_num` does the arithmetic. -/
@[book "exr:bvp-lean"]
theorem bvpLean : BvpLean := by
  have h1 : ∫ s in (0 : ℝ)..(1 / 2), s / 2 = 1 / 16 := by
    rw [intervalIntegral.integral_div, integral_id]
    norm_num
  have h2 : ∫ s in (1 / 2 : ℝ)..1, (1 - s) / 2 = 1 / 16 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub, integral_id,
      intervalIntegral.integral_const]
    · norm_num
    · exact continuous_const.intervalIntegrable _ _
    · exact continuous_id.intervalIntegrable _ _
  unfold BvpLean
  rw [h1, h2]
  norm_num

end Math3.Solutions.N4
