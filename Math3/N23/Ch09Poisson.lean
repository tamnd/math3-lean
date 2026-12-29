/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Math3.Core

/-!
# Poisson's integral for the Bessel functions

The proof integrates the power series of the cosine term by term. Each term is a beta integral.
-/

open Complex Filter MeasureTheory Set
open scoped Nat Real Topology

namespace Math3.N23

/-! ## The beta integral with trigonometric functions -/

/-- The function `cos^(2m) θ sin^(2ν) θ`. -/
private noncomputable def trigPow (ν : ℂ) (m : ℕ) (θ : ℝ) : ℂ :=
  (Real.cos θ : ℂ) ^ (2 * m) * (Real.sin θ : ℂ) ^ (2 * ν)

private theorem sq_cpow {c : ℝ} (hc : 0 < c) (w : ℂ) :
    ((c ^ 2 : ℝ) : ℂ) ^ w = (c : ℂ) ^ (2 * w) := by
  have h1 : (c : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hc.le
  have h2 := cpow_nat_mul' (x := (c : ℂ)) (n := 2) (by rw [h1, mul_zero]; linarith [Real.pi_pos])
    (by rw [h1, mul_zero]; exact Real.pi_pos.le) w
  rw [Complex.ofReal_pow, ← h2]
  norm_num

private theorem image_cos_sq :
    (fun θ : ℝ => Real.cos θ ^ 2) '' Ioo 0 (π / 2) = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have h1 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have h2 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have h3 := Real.sin_sq_add_cos_sq θ
    exact ⟨by positivity, by nlinarith⟩
  · intro hx
    have h1 : 0 < √x := Real.sqrt_pos.2 hx.1
    have h2 : √x < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow]
      exact hx.2
    refine ⟨Real.arccos √x, ⟨Real.arccos_pos.2 h2, Real.arccos_lt_pi_div_two.2 h1⟩, ?_⟩
    change Real.cos (Real.arccos √x) ^ 2 = x
    rw [Real.cos_arccos (by linarith) h2.le, Real.sq_sqrt hx.1.le]

private theorem injOn_cos_sq : InjOn (fun θ : ℝ => Real.cos θ ^ 2) (Ioo 0 (π / 2)) := by
  intro s hs t ht hst
  have hpi := Real.pi_pos
  have h1 : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩
  have h2 : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩
  have h3 : Real.cos s ^ 2 = Real.cos t ^ 2 := hst
  exact Real.injOn_cos ⟨hs.1.le, by linarith [hs.2]⟩ ⟨ht.1.le, by linarith [ht.2]⟩
    ((sq_eq_sq₀ h1.le h2.le).1 h3)

private theorem hasDerivAt_cos_sq (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => Real.cos θ ^ 2) (-(2 * Real.cos θ * Real.sin θ)) θ := by
  have h1 := (Real.hasDerivAt_cos θ).fun_pow 2
  refine h1.congr_deriv ?_
  push_cast
  ring

private theorem abs_deriv_smul_eq (ν : ℂ) (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    |(-(2 * Real.cos θ * Real.sin θ))| • (((Real.cos θ ^ 2 : ℝ) : ℂ) ^ ((m : ℂ) + 1 / 2 - 1) *
      (1 - ((Real.cos θ ^ 2 : ℝ) : ℂ)) ^ (ν + 1 / 2 - 1)) = 2 * trigPow ν m θ := by
  have hpi := Real.pi_pos
  have h1 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have h2 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
  have h3 : (1 : ℂ) - ((Real.cos θ ^ 2 : ℝ) : ℂ) = ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
    rw [Real.sin_sq, Complex.ofReal_sub, Complex.ofReal_one]
  have hc : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
  have hs : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2.ne'
  have h4 : 2 * ((m : ℂ) + 1 / 2 - 1) = ((2 * m : ℕ) : ℂ) - 1 := by
    push_cast
    ring
  have h5 : 2 * (ν + 1 / 2 - 1) = 2 * ν - 1 := by ring
  rw [h3, sq_cpow h1, sq_cpow h2, h4, h5, cpow_sub _ _ hc, cpow_sub _ _ hs, cpow_one, cpow_one,
    cpow_natCast, abs_neg, abs_of_pos (by positivity), Complex.real_smul, trigPow]
  push_cast
  push_cast at hc hs
  field_simp

private theorem trigPow_half {ν : ℂ} (hν : -(1 / 2) < ν.re) (m : ℕ) :
    IntervalIntegrable (trigPow ν m) volume 0 (π / 2) ∧
      2 * ∫ θ in (0 : ℝ)..π / 2, trigPow ν m θ = betaIntegral ((m : ℂ) + 1 / 2) (ν + 1 / 2) := by
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have hu : 0 < ((m : ℂ) + 1 / 2).re := by
    have h1 : ((m : ℂ) + 1 / 2).re = m + 1 / 2 := by simp
    rw [h1]
    positivity
  have hv : 0 < (ν + 1 / 2).re := by
    have h1 : (ν + 1 / 2).re = ν.re + 1 / 2 := by simp
    rw [h1]
    linarith
  have hd : ∀ θ ∈ Ioo 0 (π / 2), HasDerivWithinAt (fun θ : ℝ => Real.cos θ ^ 2)
      (-(2 * Real.cos θ * Real.sin θ)) (Ioo 0 (π / 2)) θ := fun θ _ =>
    (hasDerivAt_cos_sq θ).hasDerivWithinAt
  set g : ℝ → ℂ := fun x => (x : ℂ) ^ ((m : ℂ) + 1 / 2 - 1) * (1 - (x : ℂ)) ^ (ν + 1 / 2 - 1)
    with hg
  constructor
  · have h1 : IntegrableOn g (Ioo 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (betaIntegral_convergent hu hv)).mono_set Ioo_subset_Ioc_self
    rw [← image_cos_sq, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd
      injOn_cos_sq] at h1
    have h2 : IntegrableOn (fun θ => 2 * trigPow ν m θ) (Ioo 0 (π / 2)) :=
      h1.congr_fun (fun θ hθ => abs_deriv_smul_eq ν m hθ) measurableSet_Ioo
    have h3 : IntegrableOn (fun θ => (2 : ℂ)⁻¹ * (2 * trigPow ν m θ)) (Ioo 0 (π / 2)) :=
      h2.const_mul _
    simp only [inv_mul_cancel_left₀ (two_ne_zero' ℂ)] at h3
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hpi (by simp) (by simp)).2 h3
  · rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← image_cos_sq,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd injOn_cos_sq,
      intervalIntegral.integral_of_le hpi, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun θ hθ => (abs_deriv_smul_eq ν m hθ).symm

private theorem trigPow_pi_sub (ν : ℂ) (m : ℕ) (θ : ℝ) :
    trigPow ν m (π - θ) = trigPow ν m θ := by
  rw [trigPow, trigPow, Real.cos_pi_sub, Real.sin_pi_sub, Complex.ofReal_neg, Even.neg_pow]
  exact even_two_mul m

private theorem trigPow_full {ν : ℂ} (hν : -(1 / 2) < ν.re) (m : ℕ) :
    IntervalIntegrable (trigPow ν m) volume 0 π ∧
      ∫ θ in (0 : ℝ)..π, trigPow ν m θ = betaIntegral ((m : ℂ) + 1 / 2) (ν + 1 / 2) := by
  obtain ⟨h1, h2⟩ := trigPow_half hν m
  have h3 : (fun θ => trigPow ν m (π - θ)) = trigPow ν m := funext (trigPow_pi_sub ν m)
  have h4 : IntervalIntegrable (trigPow ν m) volume (π / 2) π := by
    have h5 := h1.comp_sub_left π (by simp)
    rw [h3, sub_zero, sub_half] at h5
    exact h5.symm
  refine ⟨h1.trans h4, ?_⟩
  have h6 : ∫ θ in (π / 2)..π, trigPow ν m θ = ∫ θ in (0 : ℝ)..π / 2, trigPow ν m θ := by
    have h7 := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2) (trigPow ν m) π
    rw [h3, sub_zero, sub_half] at h7
    exact h7.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h4, h6, ← h2, two_mul]

/-! ## The values of the gamma function -/

private theorem Gamma_add_half_mul (m : ℕ) :
    Gamma ((m : ℂ) + 1 / 2) * (4 ^ m * (m ! : ℂ)) = ((2 * m)! : ℂ) * (√π : ℝ) := by
  induction m with
  | zero =>
    have h1 : Gamma ((1 / 2 : ℝ) : ℂ) = ((√π : ℝ) : ℂ) := by
      rw [Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
    push_cast at h1
    simpa using h1
  | succ m ih =>
    have h1 : ((2 * (m + 1))! : ℂ) = (2 * m + 2) * ((2 * m + 1) * (2 * m)!) := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have h2 : (m : ℂ) + 1 / 2 ≠ 0 := by
      intro h
      have h3 := congrArg Complex.re h
      have h4 : ((m : ℂ) + 1 / 2).re = m + 1 / 2 := by simp
      rw [h4, Complex.zero_re] at h3
      have h5 : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith
    have h3 : ((m + 1 : ℕ) : ℂ) + 1 / 2 = (m : ℂ) + 1 / 2 + 1 := by
      push_cast
      ring
    rw [h1, h3, Complex.Gamma_add_one _ h2, Nat.factorial_succ]
    push_cast
    linear_combination (2 * (m : ℂ) + 2) * (2 * m + 1) * ih

private theorem poisson_coeff {ν : ℂ} (hν : -(1 / 2) < ν.re) (m : ℕ) (z : ℂ) :
    (-1) ^ m * z ^ (2 * m) / ((2 * m)! : ℂ) * betaIntegral ((m : ℂ) + 1 / 2) (ν + 1 / 2) =
      (√π : ℝ) * Gamma (ν + 1 / 2) *
        ((-(z / 2) ^ 2) ^ m * regularizedHGFunCoeff 0 {ν + 1} m) := by
  have hu : 0 < ((m : ℂ) + 1 / 2).re := by
    have h1 : ((m : ℂ) + 1 / 2).re = m + 1 / 2 := by simp
    rw [h1]
    positivity
  have hv : 0 < (ν + 1 / 2).re := by
    have h1 : (ν + 1 / 2).re = ν.re + 1 / 2 := by simp
    rw [h1]
    linarith
  have h1 := Gamma_mul_Gamma_eq_betaIntegral hu hv
  have h2 : (m : ℂ) + 1 / 2 + (ν + 1 / 2) = ν + 1 + m := by ring
  rw [h2] at h1
  have h3 : Gamma (ν + 1 + m) ≠ 0 := by
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    have h4 : (ν + 1 + m).re = ν.re + 1 + m := by simp
    have h5 : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [h4]
    linarith
  have h4 : betaIntegral ((m : ℂ) + 1 / 2) (ν + 1 / 2) =
      Gamma ((m : ℂ) + 1 / 2) * Gamma (ν + 1 / 2) / Gamma (ν + 1 + m) := by
    rw [h1, mul_div_cancel_left₀ _ h3]
  have h5 : ((2 * m)! : ℂ) ≠ 0 := by exact_mod_cast (2 * m).factorial_ne_zero
  have h6 : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h7 : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have h8 : Gamma ((m : ℂ) + 1 / 2) = ((2 * m)! : ℂ) * (√π : ℝ) / (4 ^ m * (m ! : ℂ)) := by
    rw [← Gamma_add_half_mul m, mul_div_cancel_right₀ _ (mul_ne_zero h7 h6)]
  have h9 : (-(z / 2) ^ 2) ^ m = (-1) ^ m * z ^ (2 * m) / 4 ^ m := by
    rw [neg_pow, ← pow_mul, div_pow, pow_mul 2 2 m, mul_div_assoc]
    norm_num
  have h10 : regularizedHGFunCoeff 0 {ν + 1} m = 1 / ((m ! : ℂ) * Gamma (ν + 1 + m)) := by
    simp [regularizedHGFunCoeff]
  rw [h4, h8, h9, h10]
  field_simp

/-- **Poisson's integral.** Let `Re ν > -1/2`, and let `z` be in the slit plane. Then
`J_ν(z) = (z/2)^ν / (√π Γ(ν + 1/2)) ∫_0^π cos(z cos θ) sin^(2ν) θ dθ`, where
`sin^(2ν) θ = e^(2ν ln sin θ)` for `0 < θ < π`. The formula holds in this form for `z` outside the
slit plane too, with the values of `besselJ` and of the power in Mathlib. -/
@[book "thm:bsfn-poisson-integral"]
theorem bsfn_poisson_integral {ν : ℂ} (hν : -(1 / 2) < ν.re) (z : ℂ) :
    besselJ ν z = (z / 2) ^ ν / ((√π : ℝ) * Gamma (ν + 1 / 2)) *
      ∫ θ in (0 : ℝ)..π, cos (z * Real.cos θ) * (Real.sin θ : ℂ) ^ (2 * ν) := by
  have h0 := (trigPow_full hν 0).1
  have hsum : HasSum (fun m : ℕ => ∫ θ in (0 : ℝ)..π,
      (-1) ^ m * z ^ (2 * m) / ((2 * m)! : ℂ) * trigPow ν m θ)
      (∫ θ in (0 : ℝ)..π, cos (z * Real.cos θ) * (Real.sin θ : ℂ) ^ (2 * ν)) := by
    have hS : Summable fun m : ℕ => ‖z‖ ^ (2 * m) / ((2 * m)! : ℝ) :=
      (Real.summable_pow_div_factorial ‖z‖).comp_injective (i := fun m : ℕ => 2 * m)
        fun a b hab => by
          have : 2 * a = 2 * b := hab
          lia
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m θ => ‖z‖ ^ (2 * m) / ((2 * m)! : ℝ) * ‖trigPow ν 0 θ‖) (fun m => ?_) (fun m => ?_)
      ?_ ?_ ?_
    · exact ((trigPow_full hν m).1.const_mul _).def'.aestronglyMeasurable
    · refine Eventually.of_forall fun θ _ => ?_
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        Complex.norm_natCast, trigPow, trigPow, norm_mul, norm_mul, mul_zero, pow_zero, norm_one,
        one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))
    · exact Eventually.of_forall fun θ _ => hS.mul_right _
    · simp only [tsum_mul_right]
      exact h0.norm.const_mul _
    · refine Eventually.of_forall fun θ _ => ?_
      refine ((Complex.hasSum_cos (z * Real.cos θ)).mul_right
        ((Real.sin θ : ℂ) ^ (2 * ν))).congr_fun fun m => ?_
      rw [trigPow, mul_pow]
      ring
  have hG : ((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2) ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne') ?_
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    have h1 : (ν + 1 / 2).re = ν.re + 1 / 2 := by simp
    rw [h1]
    linarith
  have hF : ∫ θ in (0 : ℝ)..π, cos (z * Real.cos θ) * (Real.sin θ : ℂ) ^ (2 * ν) =
      (√π : ℝ) * Gamma (ν + 1 / 2) * regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2) := by
    have h1 : regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2) =
        ∑' m : ℕ, (-(z / 2) ^ 2) ^ m * regularizedHGFunCoeff 0 {ν + 1} m := by
      rw [regularizedHGFun, FormalMultilinearSeries.sum]
      exact tsum_congr fun n => by simp
    rw [h1, ← hsum.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [intervalIntegral.integral_const_mul, (trigPow_full hν m).2, poisson_coeff hν m z]
  rw [hF, besselJ, ← mul_assoc, div_mul_cancel₀ _ hG]

end Math3.N23
