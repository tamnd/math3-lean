/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Math3.Exercises.N2.Ch11ChangeOfVariables

/-!
# N2 Multivariable Calculus, Chapter 11: solutions

The solutions of the Lean exercises of Chapter 11 of N2 Multivariable Calculus, stated in
`Math3.Exercises.N2.Ch11ChangeOfVariables`. Each proof here is complete.
-/

namespace Math3.Solutions.N2

open MeasureTheory Set Real Math3.Exercises.N2

/-- Solution of the exercise `exr:cov-disc-lean`: change to polar coordinates with
`integral_comp_polarCoord_symm`. On the target, the function `p.1 • f (polarCoord.symm p)` is the
product of `r • 1_{r < 1}` and the constant 1, because `(r cos θ)^2 + (r sin θ)^2 = r^2`. Then
`setIntegral_prod_mul` splits the integral into `∫_0^1 r dr = 1/2` and the length `2π` of
`(-π, π)`. -/
@[book "exr:cov-disc-lean"]
theorem covDiscLean : CovDiscLean := by
  rw [CovDiscLean, ← integral_comp_polarCoord_symm, polarCoord_target]
  have key : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      p.1 • covDisc.indicator (fun _ => (1 : ℝ)) (polarCoord.symm p)
        = (Iio (1 : ℝ)).indicator (fun x => x) p.1 * 1 := by
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    have hr : 0 < r := hr
    have h : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
      nlinarith [sin_sq_add_cos_sq θ]
    by_cases h1 : r < 1
    · have : (r * cos θ, r * sin θ) ∈ covDisc := by
        change (r * cos θ) ^ 2 + (r * sin θ) ^ 2 < 1
        rw [h]; nlinarith
      simp [polarCoord_symm_apply, indicator_of_mem this, h1]
    · have : (r * cos θ, r * sin θ) ∉ covDisc := by
        change ¬ (r * cos θ) ^ 2 + (r * sin θ) ^ 2 < 1
        rw [h]; nlinarith
      simp [polarCoord_symm_apply, indicator_of_notMem this, h1]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) key,
    Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ => (Iio (1 : ℝ)).indicator (fun x => x) r)
      (fun _ : ℝ => (1 : ℝ))]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  simp [volume_real_Ioo_of_le (by linarith [pi_pos] : -π ≤ π)]
  ring

end Math3.Solutions.N2
