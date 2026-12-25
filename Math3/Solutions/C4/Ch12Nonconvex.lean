/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Linarith
import Math3.Exercises.C4.Ch12Nonconvex

/-!
# C4 Optimization, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of C4 Optimization, stated in
`Math3.Exercises.C4.Ch12Nonconvex`. The proof here is complete.
-/

namespace Math3.Solutions.C4

open Math3.Exercises.C4

/-- Solution of the exercise `exr:ncvx-lean-cubic`.
`simp` computes the derivative `3 · 0² = 0`. If `0` were a
local minimizer, then `0 ≤ y³` for all `y` in a ball around `0`, but `y = -ε/2` lies in the
ball and has `y³ < 0`. -/
@[book "exr:ncvx-lean-cubic"]
theorem ncvxLeanCubic : NcvxLeanCubic := by
  delta NcvxLeanCubic
  refine ⟨by simp, fun h => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  have hd : dist (-(ε / 2)) (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have h1 : (0 : ℝ) ^ 3 ≤ (-(ε / 2)) ^ 3 := hball hd
  have h2 : (-(ε / 2)) ^ 3 = -((ε / 2) ^ 3) := by ring
  have h3 : 0 < (ε / 2) ^ 3 := pow_pos (half_pos hε) 3
  have h4 : (0 : ℝ) ^ 3 = 0 := by norm_num
  linarith

end Math3.Solutions.C4
