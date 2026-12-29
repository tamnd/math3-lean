/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Probability.Distributions.Exponential
import Math3.P3.Ch06Inversion
import Math3.P3.Ch06LevyContinuity

/-!
# P3 Chapter 6: Characteristic functions of common laws

This module states and proves results of Chapter 6 of the volume P3.

* The Fourier inversion theorem in the form of the chapter, and a density with a given
  characteristic function.
* The characteristic functions of seven common laws.
* The triangle function and its mixtures are characteristic functions.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate FourierTransform

section Fourier

/-- The Fourier inversion theorem for the transform `x ↦ ∫ e^{-itx} f(t) dt`. -/
theorem chf_fourier_inversion {f : ℝ → ℂ} (hfc : Continuous f) (hf : Integrable f)
    (hF : Integrable (chfTransform f)) (t : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * t * x) * chfTransform f x = 2 * (Real.pi : ℂ) * f t := by
  have hpi := Real.pi_pos
  have h1 : ∀ w : ℝ, 𝓕 f w = chfTransform f (2 * Real.pi * w) := fun w => by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [smul_eq_mul]
    congr 2
    push_cast
    ring
  have h2 : Integrable (𝓕 f) := by
    have e : 𝓕 f = fun w => chfTransform f (2 * Real.pi * w) := funext h1
    rw [e]
    exact hF.comp_mul_left' (by positivity)
  have h3 := congrFun (hfc.fourierInv_fourier_eq hf h2) t
  have hi : ∀ v : ℝ, inner ℝ v t = t * v := fun v => by simp
  have h4 := Measure.integral_comp_mul_left
    (fun x : ℝ => Complex.exp (Complex.I * t * x) * chfTransform f x) (2 * Real.pi)
  have h5 : 𝓕⁻ (𝓕 f) t = ∫ v : ℝ, Complex.exp (Complex.I * t * ((2 * Real.pi * v : ℝ) : ℂ)) *
      chfTransform f (2 * Real.pi * v) := by
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [smul_eq_mul, h1, hi]
    congr 2
    push_cast
    ring
  rw [h5, h4, abs_of_pos (by positivity), Complex.real_smul] at h3
  have h6 : 2 * (Real.pi : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
  rw [← h3, ← mul_assoc, h6, one_mul]

/-- If `f` is continuous and integrable with `f(0) = 1`, and its transform is `2π r` for an
integrable function `r ≥ 0`, then `r` is the density of a law with the characteristic function
`f`. -/
theorem chf_density_inversion {f : ℝ → ℂ} (hfc : Continuous f) (hf : Integrable f) (h0 : f 0 = 1)
    {r : ℝ → ℝ} (hrm : Measurable r) (hr : Integrable r) (hr0 : ∀ x, 0 ≤ r x)
    (h : ∀ᵐ x : ℝ, chfTransform f x = 2 * (Real.pi : ℂ) * r x) :
    IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (r x)) ∧
      chfLaw (volume.withDensity fun x => ENNReal.ofReal (r x)) = f := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hF : Integrable (chfTransform f) :=
    (hr.ofReal.const_mul (2 * (Real.pi : ℂ))).congr (h.mono fun x hx => hx.symm)
  have h1 : ∀ t, chfLaw (volume.withDensity fun x => ENNReal.ofReal (r x)) t =
      ∫ x : ℝ, (r x : ℂ) * Complex.exp (Complex.I * t * x) := fun t => by
    rw [chfLaw, integral_withDensity_eq_integral_toReal_smul hrm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (hr0 x), Complex.real_smul]
  have h2 : ∀ t, chfLaw (volume.withDensity fun x => ENNReal.ofReal (r x)) t = f t := fun t => by
    have h3 : ∫ x : ℝ, (r x : ℂ) * Complex.exp (Complex.I * t * x) =
        ∫ x : ℝ, (2 * (Real.pi : ℂ))⁻¹ * (Complex.exp (Complex.I * t * x) * chfTransform f x) := by
      refine integral_congr_ae ?_
      filter_upwards [h] with x hx
      rw [hx]
      field_simp
    rw [h1, h3, integral_const_mul, chf_fourier_inversion hfc hf hF, ← mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero hpi), one_mul]
  have h4 : ∫ x, r x = 1 := by
    have h5 := h1 0
    rw [h2, h0] at h5
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at h5
    rw [integral_complex_ofReal] at h5
    exact_mod_cast h5.symm
  refine ⟨⟨?_⟩, funext h2⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hr (ae_of_all _ hr0), h4, ENNReal.ofReal_one]

/-- An integral over the line, folded to the half line. -/
theorem chf_integral_split {h : ℝ → ℂ} (hh : Integrable h) :
    ∫ t, h t = ∫ t in Ioi (0 : ℝ), (h t + h (-t)) := by
  rw [integral_add hh.integrableOn hh.comp_neg.integrableOn, integral_comp_neg_Ioi, neg_zero,
    add_comm]
  exact (intervalIntegral.integral_Iic_add_Ioi hh.integrableOn hh.integrableOn).symm

end Fourier

section Cauchy

/-- The function `e^{-|t|}` is integrable. -/
theorem chf_integrable_exp_neg_abs : Integrable fun t : ℝ => Real.exp (-|t|) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul 2)
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t => ?_)
  have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg t)
  rw [sq_abs] at h
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith [abs_nonneg t]

/-- The transform of `e^{-|t|}` is `2 / (1 + x²)`. -/
theorem chf_transform_exp_neg_abs (x : ℝ) :
    chfTransform (fun t => ((Real.exp (-|t|) : ℝ) : ℂ)) x =
      2 * (Real.pi : ℂ) * (cauchyPDFReal 0 1 x : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have ha : (-1 - Complex.I * x).re < 0 := by simp
  have hb : (-1 + Complex.I * x).re < 0 := by simp
  have ha0 : -1 - Complex.I * (x : ℂ) ≠ 0 := fun h => by rw [h] at ha; exact lt_irrefl _ ha
  have hb0 : -1 + Complex.I * (x : ℂ) ≠ 0 := fun h => by rw [h] at hb; exact lt_irrefl _ hb
  have key : (-1 - Complex.I * (x : ℂ)) * (-1 + Complex.I * x) = (x : ℂ) ^ 2 + 1 := by
    linear_combination (-(x : ℂ) ^ 2) * Complex.I_sq
  have h1 : ∀ t ∈ Ioi (0 : ℝ),
      Complex.exp (-(Complex.I * t * x)) * ((Real.exp (-|t|) : ℝ) : ℂ) +
        Complex.exp (-(Complex.I * ((-t : ℝ) : ℂ) * x)) * ((Real.exp (-|-t|) : ℝ) : ℂ) =
      Complex.exp ((-1 - Complex.I * x) * t) + Complex.exp ((-1 + Complex.I * x) * t) := by
    intro t ht
    rw [abs_neg, abs_of_pos (mem_Ioi.1 ht), Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2 <;> push_cast <;> ring
  have hI : Integrable fun t : ℝ =>
      Complex.exp (-(Complex.I * t * x)) * ((Real.exp (-|t|) : ℝ) : ℂ) :=
    chfTransform_integrable (chf_integrable_exp_neg_abs.ofReal (𝕜 := ℂ)) x
  rw [chfTransform, chf_integral_split hI, setIntegral_congr_fun measurableSet_Ioi h1,
    integral_add (integrableOn_exp_mul_complex_Ioi ha 0) (integrableOn_exp_mul_complex_Ioi hb 0),
    integral_exp_mul_complex_Ioi ha, integral_exp_mul_complex_Ioi hb, Complex.ofReal_zero, mul_zero,
    mul_zero, Complex.exp_zero, div_add_div _ _ ha0 hb0, key, cauchyPDFReal_def]
  have h2 : (x : ℂ) ^ 2 + 1 ≠ 0 := key ▸ mul_ne_zero ha0 hb0
  push_cast
  rw [sub_zero, one_pow]
  field_simp
  ring

/-- The characteristic function of the standard Cauchy law is `e^{-|t|}`. -/
theorem chf_cauchy (t : ℝ) :
    chfLaw (cauchyMeasure 0 1) t = ((Real.exp (-|t|) : ℝ) : ℂ) := by
  have e : ∀ x, cauchyPDFReal 0 1 x = Real.pi⁻¹ * (1 + x ^ 2)⁻¹ := fun x => by
    rw [cauchyPDFReal_def, NNReal.coe_one, mul_one, sub_zero, one_pow, add_comm]
  have hr : Integrable (cauchyPDFReal 0 1) :=
    (integrable_inv_one_add_sq.const_mul Real.pi⁻¹).congr (ae_of_all _ fun x => (e x).symm)
  have hpi := Real.pi_pos
  have h := chf_density_inversion (f := fun t => ((Real.exp (-|t|) : ℝ) : ℂ))
    (r := cauchyPDFReal 0 1) (by fun_prop) (chf_integrable_exp_neg_abs.ofReal (𝕜 := ℂ)) (by simp)
    (measurable_cauchyPDFReal 0 1) hr (fun x => by rw [e]; positivity)
    (ae_of_all _ chf_transform_exp_neg_abs)
  rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
  exact congrFun h.2 t

end Cauchy

section Table

/-- The characteristic function of the uniform law on `[-1, 1]` is `sin t / t`. -/
theorem chf_uniform (t : ℝ) :
    chfLaw ((2⁻¹ : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 1)) t = (Real.sinc t : ℂ) := by
  have h2 : (2⁻¹ : ℝ≥0∞).toReal = 2⁻¹ := by rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [chfLaw, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), h2, Complex.real_smul]
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, Real.sinc_zero,
      intervalIntegral.integral_const, Complex.real_smul]
    norm_num
  · have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have e1 : Complex.exp (Complex.I * t * ((1 : ℝ) : ℂ)) =
        (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
      rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, Complex.ofReal_one, mul_one,
        mul_comm]
    have e2 : Complex.exp (Complex.I * t * ((-1 : ℝ) : ℂ)) =
        (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
      rw [show Complex.I * (t : ℂ) * ((-1 : ℝ) : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
    rw [integral_exp_mul_complex (mul_ne_zero hI htc), e1, e2, Real.sinc_of_ne_zero ht]
    push_cast
    field_simp
    ring

/-- The characteristic function of the exponential law with the rate `r` is `r / (r - it)`. -/
theorem chf_exponential {r : ℝ} (hr : 0 < r) (t : ℝ) :
    chfLaw (expMeasure r) t = r / (r - Complex.I * t) := by
  have hre : (Complex.I * t - r : ℂ).re < 0 := by simpa using hr
  have e : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
  have hm : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  have h1 : ∀ x : ℝ, (exponentialPDF r x).toReal • Complex.exp (Complex.I * t * x) =
      (Ici (0 : ℝ)).indicator (fun x : ℝ => r * Complex.exp ((Complex.I * t - r) * x)) x := by
    intro x
    rw [exponentialPDF_eq]
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, ENNReal.toReal_ofReal (by positivity), Complex.real_smul,
        indicator_of_mem (mem_Ici.2 hx), Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc,
        ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rw [ite_eq_right hx, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul,
        indicator_of_notMem (fun h => hx h)]
  rw [chfLaw, e, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [h1]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_exp_mul_complex_Ioi hre, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    ← neg_sub (r : ℂ) (Complex.I * t), neg_div_neg_eq, mul_one_div]

/-- The characteristic function of the standard normal law is `e^{-t²/2}`. -/
theorem chf_normal (t : ℝ) :
    chfLaw (gaussianReal 0 1) t = ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) := by
  rw [chfLaw_eq_charFun, charFun_gaussianReal, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- **Proposition (characteristic functions of common laws).** The characteristic functions of seven
laws are: for Bernoulli(`p`), `1 - p + p e^{it}`; for binomial(`n`, `p`), `(1 - p + p e^{it})^n`;
for Poisson(`λ`), `exp(λ(e^{it} - 1))`; for the uniform law on `[-1, 1]`, `sin t / t` with the value
`1` at `t = 0`; for the exponential law with the rate `λ`, `λ / (λ - it)`; for the standard normal
law, `e^{-t²/2}`; for the standard Cauchy law, `e^{-|t|}`.

In Lean: the parameter `λ` is `r`, the uniform law is half of the length measure on `[-1, 1]`, and
`Real.sinc t` is `sin t / t` with the value `1` at `t = 0`. -/
@[book "prop:chf-table"]
theorem chf_table {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {N : Ω → ℕ} (hN : Measurable N) :
    (∀ p ∈ Icc (0 : ℝ) 1, P1.DlBernoulli Q N p → ∀ t : ℝ,
      chf Q (fun ω => (N ω : ℝ)) t = 1 - p + p * Complex.exp (Complex.I * t)) ∧
    (∀ n : ℕ, ∀ p ∈ Icc (0 : ℝ) 1, P1.DlBinomial Q N n p → ∀ t : ℝ,
      chf Q (fun ω => (N ω : ℝ)) t = (1 - p + p * Complex.exp (Complex.I * t)) ^ n) ∧
    (∀ r : ℝ, 0 ≤ r → P1.DlPoisson Q N r → ∀ t : ℝ,
      chf Q (fun ω => (N ω : ℝ)) t = Complex.exp (r * (Complex.exp (Complex.I * t) - 1))) ∧
    (∀ t : ℝ, chfLaw ((2⁻¹ : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 1)) t = (Real.sinc t : ℂ)) ∧
    (∀ r : ℝ, 0 < r → ∀ t : ℝ, chfLaw (expMeasure r) t = r / (r - Complex.I * t)) ∧
    (∀ t : ℝ, chfLaw (gaussianReal 0 1) t = ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ)) ∧
    ∀ t : ℝ, chfLaw (cauchyMeasure 0 1) t = ((Real.exp (-|t|) : ℝ) : ℂ) := by
  refine ⟨fun p hp h t => ?_, fun n p hp h t => chf_binomial hN hp h t,
    fun r hr h t => chf_poisson hN hr h t, chf_uniform, fun r hr t => chf_exponential hr t,
    chf_normal, chf_cauchy⟩
  rw [chf_binomial hN hp (P1.dlBinomial_one_iff.2 h) t, pow_one]

end Table

section Triangle

/-- The triangle function `(1 - |t|)₊`. -/
noncomputable def chfTriangle (t : ℝ) : ℝ := max (1 - |t|) 0

/-- The triangle function is continuous. -/
theorem chfTriangle_continuous : Continuous chfTriangle := by
  unfold chfTriangle
  fun_prop

/-- The triangle function is integrable. -/
theorem chfTriangle_integrable : Integrable chfTriangle := by
  refine chfTriangle_continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht => ?_)
  refine max_eq_right ?_
  by_contra h
  rw [not_le] at h
  exact ht (abs_le.1 (by linarith))

/-- The density `(1 - cos x) / (πx²)` is not negative. -/
theorem chf_triangleDensity_nonneg (x : ℝ) : 0 ≤ (1 - Real.cos x) / (Real.pi * x ^ 2) :=
  div_nonneg (sub_nonneg.2 (Real.cos_le_one x)) (mul_nonneg Real.pi_pos.le (sq_nonneg x))

/-- The density `(1 - cos x) / (πx²)` is integrable. -/
theorem chf_triangleDensity_integrable :
    Integrable fun x : ℝ => (1 - Real.cos x) / (Real.pi * x ^ 2) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul 4)
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (chf_triangleDensity_nonneg x)]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpi := Real.pi_pos
    have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
    have h2 := Real.neg_one_le_cos x
    have h3 : (1 - Real.cos x) * x ^ 2 ≤ 2 * x ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
    have h4 : 3 * x ^ 2 ≤ Real.pi * x ^ 2 :=
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg x)
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), mul_add, mul_one]
    linarith [sq_nonneg x]

/-- The integral of `2 cos(tx) (1 - t)` over `(0, 1)`. -/
theorem chf_triangle_integral {x : ℝ} (hx : x ≠ 0) :
    ∫ t in (0 : ℝ)..1, 2 * Real.cos (t * x) * (1 - t) = 2 * (1 - Real.cos x) / x ^ 2 := by
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => 2 * (1 - t) * Real.sin (t * x) / x - 2 * Real.cos (t * x) / x ^ 2)
      (2 * Real.cos (t * x) * (1 - t)) t := fun t => by
    have e0 : HasDerivAt (fun t : ℝ => t * x) x t := hasDerivAt_mul_const x
    have e3 : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (2 * -1) t :=
      ((hasDerivAt_id t).const_sub 1).const_mul 2
    have e4 := ((e3.mul e0.sin).div_const x).sub ((e0.cos.const_mul 2).div_const (x ^ 2))
    refine e4.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sub_self, mul_zero, zero_mul, zero_div, one_mul, Real.sin_zero, Real.cos_zero]
  ring

/-- The transform of the triangle function is `2(1 - cos x) / x²`. -/
theorem chf_transform_triangle {x : ℝ} (hx : x ≠ 0) :
    chfTransform (fun t => (chfTriangle t : ℂ)) x =
      2 * (Real.pi : ℂ) * (((1 - Real.cos x) / (Real.pi * x ^ 2) : ℝ) : ℂ) := by
  have hpi := Real.pi_ne_zero
  have e : ∀ s : ℝ, Complex.exp (-(Complex.I * s * x)) =
      (Real.cos (s * x) : ℂ) - (Real.sin (s * x) : ℂ) * Complex.I := fun s => by
    rw [show -(Complex.I * (s : ℂ) * x) = ((-(s * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
  have hneg : ∀ t, chfTriangle (-t) = chfTriangle t := fun t => by
    rw [chfTriangle, chfTriangle, abs_neg]
  have h1 : ∀ t : ℝ, Complex.exp (-(Complex.I * t * x)) * (chfTriangle t : ℂ) +
      Complex.exp (-(Complex.I * ((-t : ℝ) : ℂ) * x)) * (chfTriangle (-t) : ℂ) =
        ((2 * Real.cos (t * x) * chfTriangle t : ℝ) : ℂ) := fun t => by
    rw [e, e, hneg, neg_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hI : Integrable fun t : ℝ => Complex.exp (-(Complex.I * t * x)) * (chfTriangle t : ℂ) :=
    chfTransform_integrable (chfTriangle_integrable.ofReal (𝕜 := ℂ)) x
  rw [chfTransform, chf_integral_split hI]
  simp only [h1]
  have h2 : ∫ t in Ioi (0 : ℝ), 2 * Real.cos (t * x) * chfTriangle t =
      ∫ t in Ioc (0 : ℝ) 1, 2 * Real.cos (t * x) * chfTriangle t := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun t ht => ?_
    have h3 : 1 < t := by
      by_contra h
      exact ht.2 ⟨ht.1, not_lt.1 h⟩
    have h4 : chfTriangle t = 0 := by
      refine max_eq_right ?_
      have := le_abs_self t
      linarith
    rw [h4, mul_zero]
  have h3 : ∫ t in Ioc (0 : ℝ) 1, 2 * Real.cos (t * x) * chfTriangle t =
      ∫ t in Ioc (0 : ℝ) 1, 2 * Real.cos (t * x) * (1 - t) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have h4 : chfTriangle t = 1 - t := by
      rw [chfTriangle, abs_of_pos ht.1, max_eq_left (sub_nonneg.2 ht.2)]
    simp only [h4]
  rw [integral_complex_ofReal, h2, h3, ← intervalIntegral.integral_of_le zero_le_one,
    chf_triangle_integral hx, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  field_simp

/-- **Proposition (mixtures of triangles).** 1. The triangle function `(1 - |t|)₊` is the
characteristic function of the law with the density `(1 - cos x) / (πx²)`. 2. For each `s > 0`,
`(1 - |t| / s)₊` is a characteristic function. 3. If `ν` is a probability on `(0, ∞)`, then
`g(t) = ∫ (1 - |t| / s)₊ dν(s)` is a characteristic function.

In Lean: `(u)₊` is `max u 0`, and a probability on `(0, ∞)` is a probability on `ℝ` which gives the
mass `0` to `(-∞, 0]`. -/
@[book "prop:chf-polya"]
theorem chf_polya :
    (IsProbabilityMeasure
        (volume.withDensity fun x : ℝ => ENNReal.ofReal ((1 - Real.cos x) / (Real.pi * x ^ 2))) ∧
      ∀ t : ℝ, chfLaw (volume.withDensity fun x : ℝ =>
        ENNReal.ofReal ((1 - Real.cos x) / (Real.pi * x ^ 2))) t = ((max (1 - |t|) 0 : ℝ) : ℂ)) ∧
    (∀ s : ℝ, 0 < s → ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ t : ℝ, chfLaw μ t = ((max (1 - |t| / s) 0 : ℝ) : ℂ)) ∧
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν (Iic 0) = 0 →
      ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
        ∀ t : ℝ, chfLaw μ t = ((∫ s, max (1 - |t| / s) 0 ∂ν : ℝ) : ℂ) := by
  obtain ⟨hp, he⟩ := chf_density_inversion (f := fun t => (chfTriangle t : ℂ))
    (r := fun x : ℝ => (1 - Real.cos x) / (Real.pi * x ^ 2))
    (Complex.continuous_ofReal.comp chfTriangle_continuous)
    (chfTriangle_integrable.ofReal (𝕜 := ℂ)) (by simp [chfTriangle]) (by fun_prop)
    chf_triangleDensity_integrable chf_triangleDensity_nonneg
    (chf_ae_ne_zero.mono fun x hx => chf_transform_triangle hx)
  have h3 : ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν (Iic 0) = 0 →
      ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
        ∀ t : ℝ, chfLaw μ t = ((∫ s, max (1 - |t| / s) 0 ∂ν : ℝ) : ℂ) := by
    intro ν hν h0
    have hpos : ∀ᵐ s ∂ν, 0 < s :=
      ae_iff.2 (measure_mono_null (fun s hs => mem_Iic.2 (not_lt.1 hs)) h0)
    have hm : Measurable fun p : ℝ × ℝ => p.2 / p.1 := measurable_snd.div measurable_fst
    generalize (volume.withDensity fun x : ℝ =>
      ENNReal.ofReal ((1 - Real.cos x) / (Real.pi * x ^ 2))) = τ at hp he
    refine ⟨(ν.prod τ).map fun p => p.2 / p.1, inferInstance, fun t => ?_⟩
    have hint : Integrable (fun p : ℝ × ℝ => Complex.exp (Complex.I * t * ((p.2 / p.1 : ℝ) : ℂ)))
        (ν.prod τ) :=
      Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
        (ae_of_all _ fun p => (chf_norm_exp t _).le)
    rw [chfLaw, integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
      integral_prod _ hint, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hpos] with s hs
    have h4 := congrFun he (t / s)
    simp only [chfTriangle] at h4
    rw [abs_div, abs_of_pos hs] at h4
    rw [← h4, chfLaw]
    refine integral_congr_ae (ae_of_all _ fun x => congrArg Complex.exp ?_)
    push_cast
    ring
  refine ⟨⟨hp, fun t => congrFun he t⟩, fun s hs => ?_, h3⟩
  obtain ⟨μ, hμ, h⟩ := h3 (Measure.dirac s) inferInstance (by
    rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_notMem (not_le.2 hs)])
  exact ⟨μ, hμ, fun t => by rw [h, integral_dirac]⟩

end Triangle

end Math3.P3
