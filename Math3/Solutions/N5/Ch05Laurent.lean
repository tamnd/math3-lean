/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Math3.Exercises.N5.Ch05Laurent

/-!
# N5 Complex Analysis, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of N5 Complex Analysis, stated in
`Math3.Exercises.N5.Ch05Laurent`. The proof here is complete.
-/

namespace Math3.Solutions.N5

open Math3.Exercises.N5 Set Metric

/-- For `0 < |z| < 1` the bound `|sin z - (z - z³/6)| ≤ |z|⁵/100` of `Complex.sin_bound` gives
`|sin z| ≤ 2 |z|`. -/
theorem norm_sin_le_two_mul {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Complex.sin z‖ ≤ 2 * ‖z‖ := by
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hs := Complex.sin_bound hz
  have h1 := norm_sub_norm_le (Complex.sin z) (z - z ^ 3 / 6)
  have h2 : ‖z - z ^ 3 / 6‖ ≤ ‖z‖ + ‖z‖ ^ 3 / 6 := by
    calc ‖z - z ^ 3 / 6‖ ≤ ‖z‖ + ‖z ^ 3 / 6‖ := norm_sub_le _ _
      _ = ‖z‖ + ‖z‖ ^ 3 / 6 := by rw [norm_div, norm_pow]; norm_num
  have h3 : ‖z‖ ^ 3 ≤ ‖z‖ := pow_le_of_le_one h0 hz (by norm_num)
  have h5 : ‖z‖ ^ 5 ≤ ‖z‖ := pow_le_of_le_one h0 hz (by norm_num)
  linarith

/-- Solution of the exercise `exr:laur-lean`. The function `sin z / z` is complex
differentiable on the punctured disc, and `|sin z / z| ≤ 2` there by `norm_sin_le_two_mul`. So
`Complex.differentiableOn_update_limUnder_of_bddAbove` applies. -/
@[book "exr:laur-lean"]
theorem laurLean : LaurLean := by
  refine Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 one_pos) ?_ ?_
  · intro z hz
    exact (Complex.differentiable_sin.differentiableAt.div differentiableAt_id
      hz.2).differentiableWithinAt
  · refine ⟨2, ?_⟩
    rintro _ ⟨z, ⟨hz1, hz0⟩, rfl⟩
    have hz : ‖z‖ < 1 := by rwa [mem_ball_zero_iff] at hz1
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hsin := norm_sin_le_two_mul hz.le
    rw [Function.comp_apply, norm_div, div_le_iff₀ hpos]
    exact hsin

end Math3.Solutions.N5
