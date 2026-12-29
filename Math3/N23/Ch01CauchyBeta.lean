/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Math3.N23.Ch07Watson
import Math3.Core

/-!
# N23 Chapter 1: Cauchy's beta integral

The Fourier transform of `x^(a-1) e^(-x)` on the half-line is `Γ(a) (1 + 2πiξ)^(-a)`. For
`Re a > 0` and `Re b > 1` the exchange of a Fourier transform in an integral gives Cauchy's beta
integral. For a fixed sum `a + b` both sides are entire functions of `b`, and the identity theorem
gives the general case.
-/

namespace Math3.N23

open Complex Filter MeasureTheory Set Topology
open scoped FourierTransform Real

/-! ## The Fourier transform of the gamma density -/

/-- The function `x^(a-1) e^(-x)` for `x > 0`, and `0` for `x ≤ 0`. -/
private noncomputable def gammaKernel (a : ℂ) : ℝ → ℂ :=
  (Ioi 0).indicator fun x : ℝ => cexp (-(1 * x)) * (x : ℂ) ^ (a - 1)

private theorem integrable_gammaKernel {a : ℂ} (ha : 0 < a.re) : Integrable (gammaKernel a) :=
  (integrableOn_cexp_mul_cpow ha (by simp)).integrable_indicator measurableSet_Ioi

private theorem continuous_gammaKernel {b : ℂ} (hb : 1 < b.re) : Continuous (gammaKernel b) := by
  have hb1 : 0 < (b - 1).re := by
    rw [sub_re, one_re]
    linarith
  refine continuous_indicator (fun x hx => ?_) (Continuous.continuousOn ?_)
  · rw [frontier_Ioi, mem_singleton_iff] at hx
    have h1 : b - 1 ≠ 0 := by
      intro h
      rw [h, zero_re] at hb1
      exact lt_irrefl _ hb1
    rw [hx, ofReal_zero, zero_cpow h1, mul_zero]
  · refine continuous_iff_continuousAt.2 fun x => ?_
    exact ContinuousAt.mul (by fun_prop) (continuousAt_ofReal_cpow_const x _ (Or.inl hb1))

private theorem fourier_gammaKernel {a : ℂ} (ha : 0 < a.re) (ξ : ℝ) :
    𝓕 (gammaKernel a) ξ = Complex.Gamma a * (1 + ((2 * π * ξ : ℝ) : ℂ) * I) ^ (-a) := by
  have hz : 0 < (1 + ((2 * π * ξ : ℝ) : ℂ) * I).re := by simp
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_cexp_mul_cpow ha hz,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · simp only [gammaKernel, indicator_of_mem hx, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · simp only [gammaKernel, indicator_of_notMem hx, smul_zero]

/-! ## The integrand -/

/-- The integrand of Cauchy's beta integral. -/
private noncomputable def cauchyBeta (a b : ℂ) (t : ℝ) : ℂ :=
  (1 + (t : ℂ) * I) ^ (-a) * (1 - (t : ℂ) * I) ^ (-b)

private theorem one_add_mul_I_ne_zero (t : ℝ) : 1 + (t : ℂ) * I ≠ 0 := fun h => by
  have h1 := congrArg re h
  simp at h1

private theorem one_sub_mul_I_eq (t : ℝ) : 1 - (t : ℂ) * I = 1 + ((-t : ℝ) : ℂ) * I := by
  push_cast
  ring

private theorem norm_line_cpow_le (w : ℂ) (t : ℝ) :
    ‖(1 + (t : ℂ) * I) ^ w‖ ≤ (1 + ‖t‖ ^ 2) ^ (w.re / 2) * Real.exp (π * |w.im|) := by
  have h1 : ‖1 + (t : ℂ) * I‖ = (1 + ‖t‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]
    have h2 := norm_add_mul_I 1 t
    rw [ofReal_one, one_pow] at h2
    exact h2
  have h0 : (0 : ℝ) ≤ 1 + ‖t‖ ^ 2 := by positivity
  rw [norm_cpow_of_ne_zero (one_add_mul_I_ne_zero t), h1, ← Real.rpow_mul h0, div_eq_mul_inv,
    ← Real.exp_neg, one_div_mul_eq_div]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg h0 _)
  calc -(arg (1 + (t : ℂ) * I) * w.im) ≤ |arg (1 + (t : ℂ) * I) * w.im| := neg_le_abs _
    _ = |arg (1 + (t : ℂ) * I)| * |w.im| := abs_mul _ _
    _ ≤ π * |w.im| := mul_le_mul_of_nonneg_right (abs_arg_le_pi _) (abs_nonneg _)

private theorem norm_cauchyBeta_le (a b : ℂ) (t : ℝ) :
    ‖cauchyBeta a b t‖ ≤
      Real.exp (π * |a.im| + π * |b.im|) * (1 + ‖t‖ ^ 2) ^ (-(a + b).re / 2) := by
  have h0 : (0 : ℝ) < 1 + ‖t‖ ^ 2 := by positivity
  have h1 := norm_line_cpow_le (-a) t
  have h2 := norm_line_cpow_le (-b) (-t)
  rw [norm_neg] at h2
  rw [cauchyBeta, norm_mul, one_sub_mul_I_eq]
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
  have h3 : -(a + b).re / 2 = (-a).re / 2 + (-b).re / 2 := by
    rw [add_re, neg_re, neg_re]
    ring
  rw [h3, Real.rpow_add h0, Real.exp_add, neg_im, neg_im, abs_neg, abs_neg]
  ring

private theorem continuous_cauchyBeta (a b : ℂ) : Continuous (cauchyBeta a b) := by
  have h1 : Continuous fun t : ℝ => 1 + (t : ℂ) * I := by fun_prop
  have h2 : Continuous fun t : ℝ => 1 - (t : ℂ) * I := by fun_prop
  refine (h1.cpow continuous_const fun t => ?_).mul (h2.cpow continuous_const fun t => ?_)
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)

private theorem integrable_majorant {c : ℂ} (hc : 1 < c.re) (C : ℝ) :
    Integrable fun t : ℝ => C * (1 + ‖t‖ ^ 2) ^ (-c.re / 2) := by
  refine (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := c.re) ?_).const_mul C
  rw [Module.finrank_self, Nat.cast_one]
  exact hc

private theorem integrable_cauchyBeta {a b : ℂ} (h : 1 < (a + b).re) :
    Integrable (cauchyBeta a b) :=
  (integrable_majorant h _).mono' (continuous_cauchyBeta a b).aestronglyMeasurable
    (Eventually.of_forall fun t => norm_cauchyBeta_le a b t)

/-! ## The formula for `Re b > 1` -/

private theorem gammaKernel_mul (a b : ℂ) (x : ℝ) : gammaKernel a x * gammaKernel b x =
    (Ioi 0).indicator (fun x : ℝ => (x : ℂ) ^ (a + b - 1 - 1) * cexp (-((2 : ℝ) * x))) x := by
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hx)
    simp only [gammaKernel, indicator_of_mem hx]
    rw [show a + b - 1 - 1 = (a - 1) + (b - 1) by ring, cpow_add _ _ hx0,
      show -(((2 : ℝ) : ℂ) * (x : ℂ)) = -(1 * (x : ℂ)) + -(1 * (x : ℂ)) by push_cast; ring,
      Complex.exp_add]
    ring
  · simp only [gammaKernel, indicator_of_notMem hx, mul_zero]

private theorem cauchyBeta_aux {a b : ℂ} (ha : 0 < a.re) (hb : 1 < b.re) :
    ∫ t : ℝ, cauchyBeta a b t =
      π * 2 ^ (2 - (a + b)) * Complex.Gamma (a + b - 1) *
        ((Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹) := by
  have hb0 : 0 < b.re := one_pos.trans hb
  have hGa := Complex.Gamma_ne_zero_of_re_pos ha
  have hGb := Complex.Gamma_ne_zero_of_re_pos hb0
  have hc : 0 < (a + b - 1).re := by
    rw [sub_re, add_re, one_re]
    linarith
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  have hinv (ξ : ℝ) : 𝓕⁻ (gammaKernel b) ξ =
      Complex.Gamma b * (1 - ((2 * π * ξ : ℝ) : ℂ) * I) ^ (-b) := by
    rw [Real.fourierInv_eq_fourier_neg, fourier_gammaKernel hb0, one_sub_mul_I_eq, mul_neg]
  have hline : Integrable fun t : ℝ => (1 - (t : ℂ) * I) ^ (-b) := by
    have h1 := integrable_cauchyBeta (a := 0) (b := b) (by rwa [zero_add])
    refine h1.congr (Eventually.of_forall fun t => ?_)
    simp only [cauchyBeta, neg_zero, cpow_zero, one_mul]
  have hFi : Integrable (𝓕⁻ (gammaKernel b)) := by
    refine ((hline.comp_mul_left' h2pi).const_mul (Complex.Gamma b)).congr
      (Eventually.of_forall fun ξ => ?_)
    exact (hinv ξ).symm
  have hF : Integrable (𝓕 (gammaKernel b)) := by
    refine hFi.comp_neg.congr (Eventually.of_forall fun ξ => ?_)
    simp only [Real.fourierInv_eq_fourier_neg, neg_neg]
  have h1 : ∫ ξ : ℝ, 𝓕 (gammaKernel a) ξ • 𝓕⁻ (gammaKernel b) ξ =
      ∫ x : ℝ, gammaKernel a x • 𝓕 (𝓕⁻ (gammaKernel b)) x := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner (integrable_gammaKernel ha) hFi)
  rw [(continuous_gammaKernel hb).fourier_fourierInv_eq (integrable_gammaKernel hb0) hF] at h1
  have h2 : ∫ ξ : ℝ, 𝓕 (gammaKernel a) ξ • 𝓕⁻ (gammaKernel b) ξ =
      Complex.Gamma a * Complex.Gamma b * ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, cauchyBeta a b t := by
    have h3 := Measure.integral_comp_mul_left (cauchyBeta a b) (2 * π)
    rw [abs_of_nonneg (by positivity), real_smul, ofReal_inv] at h3
    rw [mul_assoc, ← h3, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [smul_eq_mul, fourier_gammaKernel ha, hinv, cauchyBeta]
    ring
  have h4 : ∫ x : ℝ, gammaKernel a x • gammaKernel b x =
      (1 / (2 : ℝ) : ℂ) ^ (a + b - 1) * Complex.Gamma (a + b - 1) := by
    rw [← integral_cpow_mul_exp_neg_mul_Ioi hc two_pos, ← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (Eventually.of_forall fun x => gammaKernel_mul a b x)
  rw [h2, h4] at h1
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h5 : (1 / ((2 : ℝ) : ℂ)) ^ (a + b - 1) * 2 = 2 ^ (2 - (a + b)) := by
    have h6 : ((2 : ℝ) : ℂ).arg ≠ π := by
      rw [arg_ofReal_of_nonneg two_pos.le]
      exact Real.pi_pos.ne
    rw [one_div, inv_cpow _ _ h6, ← cpow_neg, ofReal_ofNat,
      show 2 - (a + b) = -(a + b - 1) + 1 by ring, cpow_add _ _ two_ne_zero, cpow_one]
  rw [← h5]
  have h7 : ((2 * π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h2pi
  have h8 : ∫ t : ℝ, cauchyBeta a b t = ((2 * π : ℝ) : ℂ) *
      ((Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹) *
        ((1 / ((2 : ℝ) : ℂ)) ^ (a + b - 1) * Complex.Gamma (a + b - 1)) := by
    rw [← h1]
    field_simp
  rw [h8]
  push_cast
  ring

/-! ## The general case -/

private theorem differentiable_cauchyBeta (c : ℂ) (t : ℝ) :
    Differentiable ℂ fun b => cauchyBeta (c - b) b t := by
  have h1 : 1 - (t : ℂ) * I ≠ 0 := by
    rw [one_sub_mul_I_eq]
    exact one_add_mul_I_ne_zero _
  refine Differentiable.fun_mul (fun b => ?_) fun b => ?_
  · exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl (one_add_mul_I_ne_zero t))
  · exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl h1)

private theorem differentiable_integral_cauchyBeta {c : ℂ} (hc : 1 < c.re) :
    Differentiable ℂ fun b => ∫ t : ℝ, cauchyBeta (c - b) b t := by
  have hi (b : ℂ) : Integrable (cauchyBeta (c - b) b) :=
    integrable_cauchyBeta (by rwa [sub_add_cancel])
  have h1 (b : ℂ) : ∫ t : ℝ, cauchyBeta (c - b) b t =
      ∫ t in Ioi (0 : ℝ), (cauchyBeta (c - b) b t + cauchyBeta (c - b) b (-t)) := by
    have h2 := integral_comp_neg_Ioi 0 (cauchyBeta (c - b) b)
    rw [neg_zero] at h2
    rw [integral_add (hi b).integrableOn (hi b).comp_neg.integrableOn, h2, add_comm,
      intervalIntegral.integral_Iic_add_Ioi (hi b).integrableOn (hi b).integrableOn]
  rw [funext h1, ← differentiableOn_univ]
  refine (gmfn_parameter isOpen_univ
    (f := fun t b => cauchyBeta (c - b) b t + cauchyBeta (c - b) b (-t)) (fun b _ => ?_)
    (fun t _ => ?_) fun K _ hK => ?_).1
  · exact ((hi b).add (hi b).comp_neg).aestronglyMeasurable.restrict
  · exact ((differentiable_cauchyBeta c t).fun_add
      (differentiable_cauchyBeta c (-t))).differentiableOn
  · have hcont : Continuous fun b : ℂ => Real.exp (π * |(c - b).im| + π * |b.im|) := by
      have h3 : Continuous fun b : ℂ => |b.im| := Complex.continuous_im.abs
      have h4 : Continuous fun b : ℂ => |(c - b).im| :=
        (Complex.continuous_im.comp (continuous_const.sub continuous_id)).abs
      exact Real.continuous_exp.comp
        ((continuous_const.mul h4).add (continuous_const.mul h3))
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨fun t => (2 * C) * (1 + ‖t‖ ^ 2) ^ (-c.re / 2),
      (integrable_majorant hc _).integrableOn, fun t _ b hb => ?_⟩
    have h5 (s : ℝ) : ‖cauchyBeta (c - b) b s‖ ≤ C * (1 + ‖s‖ ^ 2) ^ (-c.re / 2) := by
      have h6 := norm_cauchyBeta_le (c - b) b s
      rw [sub_add_cancel] at h6
      refine h6.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact (le_abs_self _).trans (hC b hb)
    have h7 := h5 (-t)
    rw [norm_neg t] at h7
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add (h5 t) h7
      _ = _ := by ring

/-- *Cauchy's beta integral.* Let `a` and `b` be complex numbers with `Re(a + b) > 1`. Then, with
principal powers, the integral of `(1 + it)^(-a) (1 - it)^(-b)` over the real line converges
absolutely, and it is `π 2^(2 - a - b) Γ(a + b - 1) / (Γ(a) Γ(b))`. If `a` or `b` is in
`{0, -1, -2, …}`, the right side is `0`. -/
@[book "prop:gmfn-cauchy-beta"]
theorem gmfn_cauchy_beta {a b : ℂ} (hab : 1 < (a + b).re) :
    Integrable (fun t : ℝ => (1 + (t : ℂ) * I) ^ (-a) * (1 - (t : ℂ) * I) ^ (-b)) ∧
    ∫ t : ℝ, (1 + (t : ℂ) * I) ^ (-a) * (1 - (t : ℂ) * I) ^ (-b) =
      π * 2 ^ (2 - a - b) * (Complex.Gamma (a + b - 1) / (Complex.Gamma a * Complex.Gamma b)) ∧
    ((∃ n : ℕ, a = -n ∨ b = -n) →
      ∫ t : ℝ, (1 + (t : ℂ) * I) ^ (-a) * (1 - (t : ℂ) * I) ^ (-b) = 0) := by
  set c := a + b with hc
  have hformula : ∫ t : ℝ, cauchyBeta a b t =
      π * 2 ^ (2 - c) * Complex.Gamma (c - 1) *
        ((Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹) := by
    have hG := differentiable_one_div_Gamma
    have h1 : Set.EqOn (fun b => ∫ t : ℝ, cauchyBeta (c - b) b t)
        (fun b => π * 2 ^ (2 - c) * Complex.Gamma (c - 1) *
          ((Complex.Gamma (c - b))⁻¹ * (Complex.Gamma b)⁻¹)) univ := by
      refine eqOn_of_eventually_ofReal (x := (1 + c.re) / 2) isOpen_univ isPreconnected_univ
        (differentiable_integral_cauchyBeta hab).differentiableOn ?_ (mem_univ _) ?_
      · refine Differentiable.differentiableOn (Differentiable.const_mul ?_ _)
        exact (hG.comp ((differentiable_const c).sub differentiable_id)).mul hG
      · filter_upwards [Ioo_mem_nhds (show 1 < (1 + c.re) / 2 by linarith)
          (show (1 + c.re) / 2 < c.re by linarith)] with r hr
        have h2 := cauchyBeta_aux (a := c - r) (b := r)
          (by rw [sub_re, ofReal_re]; linarith [hr.2]) (by rw [ofReal_re]; exact hr.1)
        rwa [sub_add_cancel] at h2
    have h3 := h1 (mem_univ b)
    have h4 : c - b = a := by rw [hc, add_sub_cancel_right]
    simp only [h4] at h3
    exact h3
  have heq : ∫ t : ℝ, (1 + (t : ℂ) * I) ^ (-a) * (1 - (t : ℂ) * I) ^ (-b) =
      π * 2 ^ (2 - a - b) * (Complex.Gamma (c - 1) / (Complex.Gamma a * Complex.Gamma b)) := by
    refine Eq.trans hformula ?_
    rw [hc, sub_sub, div_eq_mul_inv, mul_inv]
    ring
  refine ⟨integrable_cauchyBeta hab, heq, ?_⟩
  rintro ⟨n, h | h⟩
  · rw [heq, h, Complex.Gamma_neg_nat_eq_zero, zero_mul, div_zero, mul_zero]
  · rw [heq, h, Complex.Gamma_neg_nat_eq_zero, mul_zero, div_zero, mul_zero]

end Math3.N23
