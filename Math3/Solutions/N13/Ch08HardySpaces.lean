/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Math3.Exercises.N13.Ch08HardySpaces

/-!
# N13 Harmonic Analysis, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of N13 Harmonic Analysis, stated in
`Math3.Exercises.N13.Ch08HardySpaces`. The proof here is complete.
-/

universe u v

namespace Math3.Solutions.N13

open Math3.Exercises.N13 MeasureTheory

/-- Solution of the exercise `exr:hhs-lean`.
The integral of a finite sum is the sum of the integrals. For the norm the proof uses the triangle
inequality at each point. One cannot leave out the word integrable: let `a₁ = 1` on `ℝ` and
`a₂ = 1_[0, 1] - 1`. Neither function is integrable, so in Mathlib the integrals of `a₁`, `a₂`,
`|a₁|` and `|a₂|` are `0`, but `a₁ + a₂ = 1_[0, 1]` has the integral `1`. -/
@[book "exr:hhs-lean"]
theorem hhsLean : HhsLean.{u, v} := by
  delta HhsLean
  intro α ι _ μ s c a ha h0 h1
  have hc : ∀ j ∈ s, Integrable (fun x => c j * a j x) μ :=
    fun j hj => (ha j hj).const_mul _
  constructor
  · rw [integral_finsetSum s hc]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [integral_const_mul, h0 j hj, mul_zero]
  · calc ∫ x, ‖∑ j ∈ s, c j * a j x‖ ∂μ
        ≤ ∫ x, ∑ j ∈ s, ‖c j * a j x‖ ∂μ :=
          integral_mono (integrable_finsetSum s hc).norm
            (integrable_finsetSum s fun j hj => (hc j hj).norm)
            fun x => norm_sum_le _ _
      _ = ∑ j ∈ s, ‖c j‖ * ∫ x, ‖a j x‖ ∂μ := by
          rw [integral_finsetSum s fun j hj => (hc j hj).norm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [norm_mul]
          exact integral_const_mul _ _
      _ ≤ ∑ j ∈ s, ‖c j‖ := Finset.sum_le_sum fun j hj =>
          mul_le_of_le_one_right (norm_nonneg _) (h1 j hj)

end Math3.Solutions.N13
