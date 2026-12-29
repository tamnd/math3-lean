/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Core
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# N23 Chapter 4: the theorem of Wiener and Ikehara

The theorem for a nondecreasing function and its Laplace transform, the form for Dirichlet series
without a bound for the sums as a hypothesis, and the sum of the Möbius function.

The proof uses the kernel `sinc(u/2)²`, which is the integral of `(1 - |τ|) e^{iτu}` over `[-1, 1]`.
The function `e^{-t} S(t)` decreases at most by the factor `e^{-(t - x)}` from `x` to `t`. This
replaces the theorem of Pitt.
-/

namespace Math3.N23

open MeasureTheory Set Filter Topology
open scoped FourierTransform Real ArithmeticFunction.Moebius

/-! ## The kernel -/

private noncomputable def ikehKer (u : ℝ) : ℝ := Real.sinc (u / 2) ^ 2

private theorem ikehKer_nonneg (u : ℝ) : 0 ≤ ikehKer u := sq_nonneg _

private theorem continuous_ikehKer : Continuous ikehKer :=
  (Real.continuous_sinc.comp (continuous_id.div_const 2)).pow 2

private theorem ikehKer_le_one (u : ℝ) : ikehKer u ≤ 1 := by
  rw [ikehKer, ← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)

private theorem ikehKer_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    ikehKer u = 4 * Real.sin (u / 2) ^ 2 / u ^ 2 := by
  rw [ikehKer, Real.sinc_of_ne_zero (div_ne_zero hu two_ne_zero), div_pow, div_pow]
  field_simp
  ring

private theorem ikehKer_le (u : ℝ) : ikehKer u ≤ 5 * (1 + u ^ 2)⁻¹ := by
  have h0 : ikehKer u * u ^ 2 ≤ 4 := by
    rcases eq_or_ne u 0 with rfl | hu
    · norm_num
    · rw [ikehKer_of_ne_zero hu, div_mul_cancel₀ _ (pow_ne_zero 2 hu)]
      linarith [Real.sin_sq_le_one (u / 2)]
  have h1 : (0 : ℝ) < 1 + u ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ h1, mul_add, mul_one]
  linarith [ikehKer_le_one u]

private theorem integrable_ikehKer : Integrable ikehKer := by
  refine (integrable_inv_one_add_sq.const_mul 5).mono' continuous_ikehKer.aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (ikehKer_nonneg u)]
  exact ikehKer_le u

private theorem ikehKer_integral_pos : 0 < ∫ u, ikehKer u := by
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) continuous_ikehKer integrable_ikehKer
    ikehKer_nonneg ?_
  rw [ikehKer, zero_div, Real.sinc_zero]
  norm_num

private theorem integral_one_sub_mul_cexp {z : ℂ} (hz : z ≠ 0) :
    ∫ τ in (0 : ℝ)..1, (1 - (τ : ℂ)) * Complex.exp (z * τ) =
      Complex.exp z / z ^ 2 - 1 / z ^ 2 - 1 / z := by
  have hd : ∀ τ : ℝ, HasDerivAt
      (fun t : ℝ => (1 - (t : ℂ)) * (Complex.exp (z * t) / z) + Complex.exp (z * t) / z ^ 2)
      ((1 - (τ : ℂ)) * Complex.exp (z * τ)) τ := by
    intro τ
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 τ := (hasDerivAt_id τ).ofReal_comp
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (z * t)) (Complex.exp (z * τ) * (z * 1)) τ :=
      (h0.const_mul z).cexp
    refine (((h0.const_sub 1).fun_mul (h1.div_const z)).fun_add
      (h1.div_const (z ^ 2))).congr_deriv ?_
    field_simp
    ring
  have hc : Continuous fun τ : ℝ => (1 - (τ : ℂ)) * Complex.exp (z * τ) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd τ)
    (hc.intervalIntegrable _ _), Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
    Complex.exp_zero]
  ring

private theorem ikehKer_eq {u : ℝ} (hu : u ≠ 0) :
    ∫ τ in (-1 : ℝ)..1, ((1 - |τ| : ℝ) : ℂ) * Complex.exp (((τ * u : ℝ) : ℂ) * Complex.I) =
      ikehKer u := by
  have hc : Continuous fun τ : ℝ =>
      ((1 - |τ| : ℝ) : ℂ) * Complex.exp (((τ * u : ℝ) : ℂ) * Complex.I) := by fun_prop
  have hz : (u : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hu) Complex.I_ne_zero
  have e1 : ∫ τ in (-1 : ℝ)..0, ((1 - |τ| : ℝ) : ℂ) * Complex.exp (((τ * u : ℝ) : ℂ) * Complex.I) =
      ∫ τ in (0 : ℝ)..1, (1 - (τ : ℂ)) * Complex.exp (-(u * Complex.I) * τ) := by
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := 1) (fun τ : ℝ =>
      ((1 - |τ| : ℝ) : ℂ) * Complex.exp (((τ * u : ℝ) : ℂ) * Complex.I))
    rw [neg_zero] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le zero_le_one] at hτ
    simp only [abs_neg, abs_of_nonneg hτ.1]
    push_cast
    congr 2
    ring
  have e2 : ∫ τ in (0 : ℝ)..1, ((1 - |τ| : ℝ) : ℂ) * Complex.exp (((τ * u : ℝ) : ℂ) * Complex.I) =
      ∫ τ in (0 : ℝ)..1, (1 - (τ : ℂ)) * Complex.exp ((u * Complex.I) * τ) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le zero_le_one] at hτ
    simp only [abs_of_nonneg hτ.1]
    push_cast
    congr 2
    ring
  have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (u / 2)
    rw [mul_div_cancel₀ u two_ne_zero] at h1
    linarith [Real.sin_sq_add_cos_sq (u / 2)]
  have h2 : Complex.exp (u * Complex.I) + Complex.exp (-(u * Complex.I)) =
      2 - 4 * (Real.sin (u / 2) : ℂ) ^ 2 := by
    have h3 := Complex.two_cos (u : ℂ)
    rw [← Complex.ofReal_cos, hcos, neg_mul] at h3
    rw [← h3]
    push_cast
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1), e1, e2, integral_one_sub_mul_cexp (neg_ne_zero.2 hz),
    integral_one_sub_mul_cexp hz, ikehKer_of_ne_zero hu]
  have h4 : ((u : ℂ) * Complex.I) ^ 2 = -(u : ℂ) ^ 2 := by
    rw [mul_pow, Complex.I_sq, mul_neg_one]
  rw [neg_sq, h4]
  have h5 : Complex.exp (-(u * Complex.I)) =
      2 - 4 * (Real.sin (u / 2) : ℂ) ^ 2 - Complex.exp (u * Complex.I) := by
    rw [← h2]
    ring
  rw [h5]
  push_cast
  ring

/-! ## The kernel with a scale and a centre -/

private noncomputable def ikehK (L x t : ℝ) : ℝ := ikehKer (L * x - L * t)

private theorem ikehK_nonneg (L x t : ℝ) : 0 ≤ ikehK L x t := ikehKer_nonneg _

private theorem ikehK_le_one (L x t : ℝ) : ikehK L x t ≤ 1 := ikehKer_le_one _

private theorem continuous_ikehK (L x : ℝ) : Continuous (ikehK L x) :=
  continuous_ikehKer.comp (continuous_const.sub (continuous_const.mul continuous_id))

private theorem integrable_ikehK {L : ℝ} (hL : 0 < L) (x : ℝ) : Integrable (ikehK L x) :=
  (integrable_ikehKer.comp_sub_left (L * x)).comp_mul_left' hL.ne'

private theorem setIntegral_ikehK {L : ℝ} (hL : 0 < L) (x : ℝ) :
    ∫ t in Ioi 0, ikehK L x t = L⁻¹ * ∫ u in Iio (L * x), ikehKer u := by
  have h1 : (Ioi (0 : ℝ)).indicator (ikehK L x) =
      fun t => (Iio (L * x)).indicator ikehKer (L * x - L * t) := by
    funext t
    by_cases ht : 0 < t
    · have h2 := mul_pos hL ht
      rw [indicator_of_mem (mem_Ioi.2 ht), indicator_of_mem (mem_Iio.2 (by linarith)), ikehK]
    · have h2 := mul_nonneg hL.le (neg_nonneg.2 (not_lt.1 ht))
      rw [indicator_of_notMem (fun h => ht h), indicator_of_notMem]
      intro h
      have h3 := mem_Iio.1 h
      linarith
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio, h1,
    Measure.integral_comp_mul_left (fun s => (Iio (L * x)).indicator ikehKer (L * x - s)) L,
    integral_sub_left_eq_self ((Iio (L * x)).indicator ikehKer) volume (L * x), smul_eq_mul,
    abs_of_pos (inv_pos.2 hL)]

private theorem integral_ikehK_le {L : ℝ} (hL : 0 < L) (x : ℝ) :
    ∫ t in Ioi 0, ikehK L x t ≤ L⁻¹ * ∫ u, ikehKer u := by
  rw [setIntegral_ikehK hL]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral integrable_ikehKer (ae_of_all _ ikehKer_nonneg)) (inv_pos.2 hL).le

private theorem tendsto_setIntegral_ikehK {L : ℝ} (hL : 0 < L) :
    Tendsto (fun x => ∫ t in Ioi 0, ikehK L x t) atTop (𝓝 (L⁻¹ * ∫ u, ikehKer u)) := by
  have h1 : Tendsto (fun x : ℝ => L * x) atTop atTop := tendsto_id.const_mul_atTop hL
  have h2 : Tendsto (fun x : ℝ => ∫ u in Iio (L * x), ikehKer u) atTop (𝓝 (∫ u, ikehKer u)) :=
    (aecover_Iio h1).integral_tendsto_of_countably_generated integrable_ikehKer
  exact (h2.const_mul L⁻¹).congr fun x => (setIntegral_ikehK hL x).symm

private noncomputable def ikehMass (n : ℕ) : ℝ := ∫ u in (-(n : ℝ))..n, ikehKer u

private theorem tendsto_ikehMass : Tendsto ikehMass atTop (𝓝 (∫ u, ikehKer u)) :=
  intervalIntegral_tendsto_integral integrable_ikehKer
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop

private theorem integral_window {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ∫ t in Ioc x (x + 2 / n), ikehK ((n : ℝ) ^ 2) (x + 1 / n) t =
      ((n : ℝ) ^ 2)⁻¹ * ikehMass n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e : (n : ℝ) ^ 2 * (1 / n) = n := by rw [mul_one_div, sq, mul_self_div_self]
  have e1 : (n : ℝ) ^ 2 * (x + 1 / n) - (n : ℝ) ^ 2 * (x + 2 / n) = -n := by
    linear_combination (-1 : ℝ) * e
  have e2 : (n : ℝ) ^ 2 * (x + 1 / n) - (n : ℝ) ^ 2 * x = n := by linear_combination e
  have h1 := intervalIntegral.integral_comp_sub_mul (a := x) (b := x + 2 / n) ikehKer
    (pow_pos hn' 2).ne' ((n : ℝ) ^ 2 * (x + 1 / n))
  rw [e1, e2, smul_eq_mul, intervalIntegral.integral_of_le
    (by linarith [div_pos (two_pos (α := ℝ)) hn'])] at h1
  exact h1

/-! ## From the means to the function -/

private theorem ikeh_back {h : ℝ → ℝ} (h0 : ∀ t, 0 ≤ t → 0 ≤ h t)
    (hmon : ∀ x t, 0 ≤ x → x ≤ t → Real.exp (-(t - x)) * h x ≤ h t) {t x d : ℝ} (ht : 0 ≤ t)
    (htx : t ≤ x) (hd : x - t ≤ d) : h t ≤ Real.exp d * h x :=
  calc h t = Real.exp (x - t) * (Real.exp (-(x - t)) * h t) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (x - t) * h x :=
        mul_le_mul_of_nonneg_left (hmon t x ht htx) (Real.exp_pos _).le
    _ ≤ Real.exp d * h x :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hd) (h0 x (ht.trans htx))

private theorem ikeh_upper {h : ℝ → ℝ} (h0 : ∀ t, 0 ≤ t → 0 ≤ h t)
    (hmon : ∀ x t, 0 ≤ x → x ≤ t → Real.exp (-(t - x)) * h x ≤ h t) {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : 0 ≤ x)
    (hi : IntegrableOn (fun t => ikehK ((n : ℝ) ^ 2) (x + 1 / n) t * h t) (Ioi 0)) :
    ((n : ℝ) ^ 2)⁻¹ * ikehMass n * (Real.exp (-(2 / n)) * h x) ≤
      ∫ t in Ioi 0, ikehK ((n : ℝ) ^ 2) (x + 1 / n) t * h t := by
  have hsub : Ioc x (x + 2 / n) ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_le_of_lt hx ht.1
  rw [← integral_window hn x, ← integral_mul_const]
  calc ∫ t in Ioc x (x + 2 / n), ikehK ((n : ℝ) ^ 2) (x + 1 / n) t * (Real.exp (-(2 / n)) * h x)
      ≤ ∫ t in Ioc x (x + 2 / n), ikehK ((n : ℝ) ^ 2) (x + 1 / n) t * h t := by
        refine setIntegral_mono_on ?_ (hi.mono_set hsub) measurableSet_Ioc fun t ht => ?_
        · exact ((continuous_ikehK _ _).mul continuous_const).integrableOn_Ioc
        · refine mul_le_mul_of_nonneg_left (le_trans ?_ (hmon x t hx ht.1.le)) (ikehK_nonneg _ _ _)
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [ht.2])) (h0 x hx)
    _ ≤ _ := by
        refine setIntegral_mono_set hi ?_ hsub.eventuallySubset
        exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
          mul_nonneg (ikehK_nonneg _ _ _) (h0 t (le_of_lt ht)))

private theorem ikeh_lower {h : ℝ → ℝ} (h0 : ∀ t, 0 ≤ t → 0 ≤ h t)
    (hmon : ∀ x t, 0 ≤ x → x ≤ t → Real.exp (-(t - x)) * h x ≤ h t) {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : 2 / n ≤ x) {M : ℝ} (hM : ∀ t, 0 ≤ t → h t ≤ M)
    (hi : IntegrableOn (fun t => ikehK ((n : ℝ) ^ 2) (x - 1 / n) t * h t) (Ioi 0)) :
    ∫ t in Ioi 0, ikehK ((n : ℝ) ^ 2) (x - 1 / n) t * h t ≤
      M * (((n : ℝ) ^ 2)⁻¹ * ∫ u, ikehKer u) +
        (Real.exp (2 / n) * h x - M) * (((n : ℝ) ^ 2)⁻¹ * ikehMass n) := by
  have hL : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 hn) 2
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 2 / n := ⟨x - 2 / n, by ring⟩
  have hy : 0 ≤ y := by linarith
  have e1 : y + 2 / n - 1 / n = y + 1 / (n : ℝ) := by ring
  rw [e1] at hi ⊢
  have hsub : Ioc y (y + 2 / n) ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_le_of_lt hy ht.1
  have hK := (integrable_ikehK hL (y + 1 / n)).integrableOn (s := Ioi 0)
  have hM0 : 0 ≤ M := (h0 0 le_rfl).trans (hM 0 le_rfl)
  have hi1 : IntegrableOn (fun t => M * ikehK ((n : ℝ) ^ 2) (y + 1 / n) t) (Ioi 0) :=
    Integrable.const_mul hK M
  have hi2 : IntegrableOn ((Ioc y (y + 2 / n)).indicator fun t =>
      (Real.exp (2 / n) * h (y + 2 / n) - M) * ikehK ((n : ℝ) ^ 2) (y + 1 / n) t) (Ioi 0) :=
    (Integrable.const_mul hK _).indicator measurableSet_Ioc
  have h1 : ∫ t in Ioi 0, (Ioc y (y + 2 / n)).indicator (fun t =>
      (Real.exp (2 / n) * h (y + 2 / n) - M) * ikehK ((n : ℝ) ^ 2) (y + 1 / n) t) t =
      (Real.exp (2 / n) * h (y + 2 / n) - M) * (((n : ℝ) ^ 2)⁻¹ * ikehMass n) := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 hsub, integral_const_mul,
      integral_window hn]
  calc ∫ t in Ioi 0, ikehK ((n : ℝ) ^ 2) (y + 1 / n) t * h t
      ≤ ∫ t in Ioi 0, (M * ikehK ((n : ℝ) ^ 2) (y + 1 / n) t +
          (Ioc y (y + 2 / n)).indicator (fun t =>
            (Real.exp (2 / n) * h (y + 2 / n) - M) * ikehK ((n : ℝ) ^ 2) (y + 1 / n) t) t) := by
        refine setIntegral_mono_on hi (Integrable.add hi1 hi2) measurableSet_Ioi fun t ht => ?_
        have h2 := ikehK_nonneg ((n : ℝ) ^ 2) (y + 1 / n) t
        by_cases hty : t ∈ Ioc y (y + 2 / n)
        · rw [indicator_of_mem hty]
          have h3 : h t ≤ Real.exp (2 / n) * h (y + 2 / n) :=
            ikeh_back h0 hmon (le_of_lt ht) hty.2 (by linarith [hty.1])
          have h4 := mul_le_mul_of_nonneg_left h3 h2
          linarith
        · rw [indicator_of_notMem hty, add_zero, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hM t (le_of_lt ht)) h2
    _ = M * (∫ t in Ioi 0, ikehK ((n : ℝ) ^ 2) (y + 1 / n) t) +
          (Real.exp (2 / n) * h (y + 2 / n) - M) * (((n : ℝ) ^ 2)⁻¹ * ikehMass n) := by
        rw [integral_add hi1 hi2, h1, integral_const_mul]
    _ ≤ _ := by
        have h5 := mul_le_mul_of_nonneg_left (integral_ikehK_le hL (y + 1 / n)) hM0
        linarith

private theorem tendsto_exp_two_div :
    Tendsto (fun n : ℕ => Real.exp (2 / (n : ℝ))) atTop (𝓝 1) := by
  have h1 := (Real.continuous_exp.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  rw [Real.exp_zero] at h1
  exact h1

private theorem ikeh_eventually_lt {h : ℝ → ℝ} (h0 : ∀ t, 0 ≤ t → 0 ≤ h t)
    (hmon : ∀ x t, 0 ≤ x → x ≤ t → Real.exp (-(t - x)) * h x ≤ h t) {c : ℝ}
    (hi : ∀ L : ℝ, 0 < L → ∀ x, IntegrableOn (fun t => ikehK L x t * h t) (Ioi 0))
    (hT : ∀ L : ℝ, 0 < L → Tendsto (fun x => ∫ t in Ioi 0, ikehK L x t * h t) atTop
      (𝓝 (c * (L⁻¹ * ∫ u, ikehKer u)))) {a : ℝ} (ha : c < a) : ∀ᶠ x in atTop, h x < a := by
  have hI := ikehKer_integral_pos
  have h1 := (tendsto_ikehMass.const_mul a).sub
    (tendsto_exp_two_div.mul_const (c * ∫ u, ikehKer u))
  have h2 : 0 < a * (∫ u, ikehKer u) - 1 * (c * ∫ u, ikehKer u) := by
    have := mul_lt_mul_of_pos_right ha hI
    linarith
  obtain ⟨n, hn, hn1, hnm⟩ := ((h1.eventually (lt_mem_nhds h2)).and
    ((eventually_gt_atTop 0).and (tendsto_ikehMass.eventually (lt_mem_nhds hI)))).exists
  have hL : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 hn1) 2
  have h7 : Tendsto (fun x : ℝ => x + 1 / (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_id
  have h4 : c * (∫ u, ikehKer u) < Real.exp (-(2 / (n : ℝ))) * (a * ikehMass n) := by
    have h3 := mul_lt_mul_of_pos_left (sub_pos.1 hn) (Real.exp_pos (-(2 / (n : ℝ))))
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h3
  have h5 : c * (((n : ℝ) ^ 2)⁻¹ * ∫ u, ikehKer u) <
      ((n : ℝ) ^ 2)⁻¹ * ikehMass n * (Real.exp (-(2 / (n : ℝ))) * a) :=
    calc c * (((n : ℝ) ^ 2)⁻¹ * ∫ u, ikehKer u) = ((n : ℝ) ^ 2)⁻¹ * (c * ∫ u, ikehKer u) := by ring
      _ < ((n : ℝ) ^ 2)⁻¹ * (Real.exp (-(2 / (n : ℝ))) * (a * ikehMass n)) :=
          mul_lt_mul_of_pos_left h4 (inv_pos.2 hL)
      _ = _ := by ring
  filter_upwards [((hT _ hL).comp h7).eventually (gt_mem_nhds h5), eventually_ge_atTop 0]
    with x hx hx0
  have h6 := lt_of_le_of_lt (ikeh_upper h0 hmon hn1 hx0 (hi _ hL _)) hx
  exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h6 (mul_pos (inv_pos.2 hL) hnm).le)
    (Real.exp_pos _).le

private theorem ikeh_tauber {h : ℝ → ℝ} (h0 : ∀ t, 0 ≤ t → 0 ≤ h t)
    (hmon : ∀ x t, 0 ≤ x → x ≤ t → Real.exp (-(t - x)) * h x ≤ h t) {c : ℝ}
    (hi : ∀ L : ℝ, 0 < L → ∀ x, IntegrableOn (fun t => ikehK L x t * h t) (Ioi 0))
    (hT : ∀ L : ℝ, 0 < L → Tendsto (fun x => ∫ t in Ioi 0, ikehK L x t * h t) atTop
      (𝓝 (c * (L⁻¹ * ∫ u, ikehKer u)))) : Tendsto h atTop (𝓝 c) := by
  have hI := ikehKer_integral_pos
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ikeh_eventually_lt h0 hmon hi hT ha⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ t, 0 ≤ t → h t ≤ M := by
    obtain ⟨X, hX⟩ := eventually_atTop.1 (ikeh_eventually_lt h0 hmon hi hT (lt_add_one c))
    refine ⟨max (c + 1) (Real.exp (max X 0) * h (max X 0)), fun t ht => ?_⟩
    rcases le_total (max X 0) t with h1 | h1
    · exact le_max_of_le_left (hX t ((le_max_left _ _).trans h1)).le
    · exact le_max_of_le_right (ikeh_back h0 hmon ht h1 (by linarith))
  have h1 := (tendsto_const_nhds (x := c * ∫ u, ikehKer u) (f := (atTop : Filter ℕ))).sub
    ((tendsto_const_nhds (x := M * ∫ u, ikehKer u)).add
      (((tendsto_exp_two_div.mul_const a).sub_const M).mul tendsto_ikehMass))
  have h2 : 0 < c * (∫ u, ikehKer u) -
      (M * (∫ u, ikehKer u) + (1 * a - M) * ∫ u, ikehKer u) := by
    have := mul_lt_mul_of_pos_right ha hI
    linarith
  obtain ⟨n, hn, hn1, hnm⟩ := ((h1.eventually (lt_mem_nhds h2)).and
    ((eventually_gt_atTop 0).and (tendsto_ikehMass.eventually (lt_mem_nhds hI)))).exists
  have hL : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 hn1) 2
  have h7 : Tendsto (fun x : ℝ => x - 1 / (n : ℝ)) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right atTop _ tendsto_id
  have h5 : ((n : ℝ) ^ 2)⁻¹ * (M * (∫ u, ikehKer u) +
      (Real.exp (2 / (n : ℝ)) * a - M) * ikehMass n) < c * (((n : ℝ) ^ 2)⁻¹ * ∫ u, ikehKer u) :=
    calc _ < ((n : ℝ) ^ 2)⁻¹ * (c * ∫ u, ikehKer u) :=
          mul_lt_mul_of_pos_left (sub_pos.1 hn) (inv_pos.2 hL)
      _ = _ := by ring
  filter_upwards [((hT _ hL).comp h7).eventually (lt_mem_nhds h5),
    eventually_ge_atTop (2 / (n : ℝ))] with x hx hx0
  have h6 := lt_of_lt_of_le hx (ikeh_lower h0 hmon hn1 hx0 hM (hi _ hL _))
  have h8 : ((n : ℝ) ^ 2)⁻¹ * ikehMass n * (Real.exp (2 / (n : ℝ)) * a) <
      ((n : ℝ) ^ 2)⁻¹ * ikehMass n * (Real.exp (2 / (n : ℝ)) * h x) := by
    linarith
  exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h8 (mul_pos (inv_pos.2 hL) hnm).le)
    (Real.exp_pos _).le

/-! ## The identity for the means -/

private theorem ikehK_mul_integrable (L x : ℝ) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun t => ikehK L x t * g t) (Ioi 0) := by
  refine (Integrable.norm hg).mono'
    ((continuous_ikehK L x).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  rw [norm_mul, Real.norm_of_nonneg (ikehK_nonneg L x t)]
  exact mul_le_of_le_one_left (norm_nonneg _) (ikehK_le_one L x t)

private theorem tendsto_integral_mul_exp {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun σ : ℝ => ∫ t in Ioi 0, g t * Real.exp (-(σ * t))) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi 0, g t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖) ?_ ?_
    (Integrable.norm hg) ?_
  · refine Eventually.of_forall fun σ => ?_
    have h1 : Continuous fun t : ℝ => Real.exp (-(σ * t)) := by fun_prop
    exact hg.aestronglyMeasurable.mul h1.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hσ ht).le))
  · refine ae_of_all _ fun t => ?_
    have h1 : Continuous fun σ : ℝ => g t * Real.exp (-(σ * t)) := by fun_prop
    have h2 : Tendsto (fun σ : ℝ => g t * Real.exp (-(σ * t))) (𝓝[>] 0) _ :=
      (h1.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using h2

private noncomputable def ikehQ (h : ℝ → ℝ) (c σ t : ℝ) : ℂ :=
  (((h t - c) * Real.exp (-(σ * t)) : ℝ) : ℂ)

private noncomputable def ikehPhi (h : ℝ → ℝ) (c σ ω : ℝ) : ℂ :=
  ∫ t in Ioi 0, ikehQ h c σ t * Complex.exp (-(ω * t * Complex.I))

private noncomputable def ikehW (L x τ : ℝ) : ℂ :=
  ((1 - |τ| : ℝ) : ℂ) * Complex.exp (((τ * (L * x) : ℝ) : ℂ) * Complex.I)

private theorem continuous_ikehW (L x : ℝ) : Continuous (ikehW L x) := by
  unfold ikehW
  fun_prop

private theorem norm_ikehW_le (L x : ℝ) {τ : ℝ} (hτ : τ ∈ Icc (-1 : ℝ) 1) : ‖ikehW L x τ‖ ≤ 1 := by
  have h1 : |τ| ≤ 1 := abs_le.2 ⟨hτ.1, hτ.2⟩
  rw [ikehW, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_le]
  constructor <;> linarith [abs_nonneg τ]

private theorem norm_cexp_neg_mul_mul_I (ω t : ℝ) :
    ‖Complex.exp (-(ω * t * Complex.I))‖ = 1 := by
  have h1 : -((ω : ℂ) * t * Complex.I) = ((-(ω * t) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h1, Complex.norm_exp_ofReal_mul_I]

private theorem integrableOn_exp_neg_mul {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(σ * t))) (Ioi 0) := by
  simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hσ

private theorem integrableOn_sub_mul_exp {h : ℝ → ℝ} (c : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hS : IntegrableOn (fun t => h t * Real.exp (-(σ * t))) (Ioi 0)) :
    IntegrableOn (fun t => (h t - c) * Real.exp (-(σ * t))) (Ioi 0) := by
  have h1 := Integrable.sub hS (Integrable.const_mul (integrableOn_exp_neg_mul hσ) c)
  refine h1.congr (ae_of_all _ fun t => ?_)
  exact (sub_mul _ _ _).symm

private theorem integrable_ikehQ {h : ℝ → ℝ} (c : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hS : IntegrableOn (fun t => h t * Real.exp (-(σ * t))) (Ioi 0)) :
    IntegrableOn (ikehQ h c σ) (Ioi 0) :=
  Integrable.ofReal (integrableOn_sub_mul_exp c hσ hS)

private theorem continuous_ikehPhi {h : ℝ → ℝ} (c : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hS : IntegrableOn (fun t => h t * Real.exp (-(σ * t))) (Ioi 0)) :
    Continuous (ikehPhi h c σ) := by
  have hQ := integrable_ikehQ c hσ hS
  unfold ikehPhi
  refine continuous_of_dominated (bound := fun t => ‖ikehQ h c σ t‖) (fun ω => ?_) (fun ω => ?_)
    (Integrable.norm hQ) (ae_of_all _ fun t => by fun_prop)
  · have h1 : Continuous fun t : ℝ => Complex.exp (-(ω * t * Complex.I)) := by fun_prop
    exact hQ.aestronglyMeasurable.mul h1.aestronglyMeasurable
  · refine ae_of_all _ fun t => ?_
    rw [norm_mul, norm_cexp_neg_mul_mul_I, mul_one]

private theorem ikeh_fubini {h : ℝ → ℝ} (c : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hS : IntegrableOn (fun t => h t * Real.exp (-(σ * t))) (Ioi 0)) {L : ℝ} (hL : 0 < L)
    (x : ℝ) :
    ∫ t in Ioi 0, (ikehK L x t : ℂ) * ikehQ h c σ t =
      ∫ τ in (-1 : ℝ)..1, ikehW L x τ * ikehPhi h c σ (τ * L) := by
  have hQ := integrable_ikehQ c hσ hS
  have h11 : (-1 : ℝ) ≤ 1 := by norm_num
  have hne : ∀ᵐ t : ℝ, t ≠ x := by simp [ae_iff]
  have h1 : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), (ikehK L x t : ℂ) * ikehQ h c σ t =
      ∫ τ in Ioc (-1 : ℝ) 1, ((1 - |τ| : ℝ) : ℂ) *
        Complex.exp (((τ * (L * x - L * t) : ℝ) : ℂ) * Complex.I) * ikehQ h c σ t := by
    filter_upwards [ae_restrict_of_ae hne] with t ht
    have h2 : L * x - L * t ≠ 0 := by
      rw [← mul_sub]
      exact mul_ne_zero hL.ne' (sub_ne_zero.2 (Ne.symm ht))
    rw [ikehK, ← ikehKer_eq h2, intervalIntegral.integral_of_le h11, integral_mul_const]
  have hw : Integrable (fun τ : ℝ => ‖1 - |τ|‖) (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    have h2 : Continuous fun τ : ℝ => ‖1 - |τ|‖ := by fun_prop
    exact h2.integrableOn_Ioc
  have hint : Integrable (Function.uncurry fun t τ : ℝ => ((1 - |τ| : ℝ) : ℂ) *
      Complex.exp (((τ * (L * x - L * t) : ℝ) : ℂ) * Complex.I) * ikehQ h c σ t)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc (-1 : ℝ) 1))) := by
    refine ((Integrable.norm hQ).mul_prod hw).mono' ?_ (ae_of_all _ fun z => ?_)
    · have h2 : Continuous fun z : ℝ × ℝ => ((1 - |z.2| : ℝ) : ℂ) *
          Complex.exp (((z.2 * (L * x - L * z.1) : ℝ) : ℂ) * Complex.I) := by fun_prop
      exact h2.aestronglyMeasurable.mul hQ.aestronglyMeasurable.comp_fst
    · rw [Function.uncurry, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, mul_comm]
  have h3 : ∀ τ : ℝ, (∫ t in Ioi 0, ((1 - |τ| : ℝ) : ℂ) *
      Complex.exp (((τ * (L * x - L * t) : ℝ) : ℂ) * Complex.I) * ikehQ h c σ t) =
      ikehW L x τ * ikehPhi h c σ (τ * L) := by
    intro τ
    rw [ikehPhi, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have h4 : Complex.exp (((τ * (L * x - L * t) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((τ * (L * x) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((τ * L : ℝ) : ℂ) * t * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [ikehW, h4]
    ring
  rw [integral_congr_ae h1, integral_integral_swap hint, intervalIntegral.integral_of_le h11]
  exact integral_congr_ae (ae_of_all _ h3)

private theorem ikeh_identity {h : ℝ → ℝ} (c : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hS : IntegrableOn (fun t => h t * Real.exp (-(σ * t))) (Ioi 0)) {L : ℝ} (hL : 0 < L)
    (x : ℝ) :
    ∫ t in Ioi 0, ikehK L x t * h t * Real.exp (-(σ * t)) =
      c * (∫ t in Ioi 0, ikehK L x t * Real.exp (-(σ * t))) +
        (∫ τ in (-1 : ℝ)..1, ikehW L x τ * ikehPhi h c σ (τ * L)).re := by
  have h2 : ∫ t in Ioi 0, (ikehK L x t : ℂ) * ikehQ h c σ t =
      ((∫ t in Ioi 0, ikehK L x t * ((h t - c) * Real.exp (-(σ * t))) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [ikehQ, Complex.ofReal_mul]
  have hi1 := Integrable.const_mul (ikehK_mul_integrable L x (integrableOn_exp_neg_mul hσ)) c
  have hi2 := ikehK_mul_integrable L x (integrableOn_sub_mul_exp c hσ hS)
  rw [← ikeh_fubini c hσ hS hL x, h2, Complex.ofReal_re, ← integral_const_mul,
    ← integral_add hi1 hi2]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  ring

private theorem ikeh_step {h : ℝ → ℝ} (h0 : ∀ t, 0 ≤ t → 0 ≤ h t) (c : ℝ)
    (hS : ∀ σ : ℝ, 0 < σ → IntegrableOn (fun t => h t * Real.exp (-(σ * t))) (Ioi 0)) {L : ℝ}
    (hL : 0 < L) {G : ℝ → ℂ}
    (hG : TendstoUniformlyOn (ikehPhi h c) G (𝓝[>] 0) (Icc (-L) L)) (x : ℝ) :
    IntegrableOn (fun t => ikehK L x t * h t) (Ioi 0) ∧
      ∫ t in Ioi 0, ikehK L x t * h t = c * (∫ t in Ioi 0, ikehK L x t) +
        (∫ τ in (-1 : ℝ)..1, ikehW L x τ * G (τ * L)).re := by
  have h11 : (-1 : ℝ) ≤ 1 := by norm_num
  have hR : Tendsto (fun σ => ∫ τ in (-1 : ℝ)..1, ikehW L x τ * ikehPhi h c σ (τ * L)) (𝓝[>] 0)
      (𝓝 (∫ τ in (-1 : ℝ)..1, ikehW L x τ * G (τ * L))) := by
    refine TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact ((continuous_ikehW L x).mul ((continuous_ikehPhi c hσ (hS σ hσ)).comp
        (continuous_id.mul continuous_const))).continuousOn
    · rw [Metric.tendstoUniformlyOn_iff] at hG ⊢
      intro ε hε
      filter_upwards [hG ε hε] with σ hσ τ hτ
      rw [uIcc_of_le h11] at hτ
      have h1 : τ * L ∈ Icc (-L) L := ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
      have h2 := hσ _ h1
      rw [dist_eq_norm] at h2
      have h3 : dist (ikehW L x τ * G (τ * L)) (ikehW L x τ * ikehPhi h c σ (τ * L)) < ε := by
        rw [dist_eq_norm, ← mul_sub, norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_ikehW_le L x hτ)) h2
      exact h3
  have hB := tendsto_integral_mul_exp ((integrable_ikehK hL x).integrableOn (s := Ioi 0))
  have hD : Tendsto (fun σ : ℝ => ∫ t in Ioi 0, ikehK L x t * h t * Real.exp (-(σ * t))) (𝓝[>] 0)
      (𝓝 (c * (∫ t in Ioi 0, ikehK L x t) +
        (∫ τ in (-1 : ℝ)..1, ikehW L x τ * G (τ * L)).re)) := by
    refine ((hB.const_mul c).add ((Complex.continuous_re.tendsto _).comp hR)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (ikeh_identity c hσ (hS σ hσ) hL x).symm
  have hint' : ∀ σ : ℝ, 0 < σ →
      IntegrableOn (fun t => ikehK L x t * h t * Real.exp (-(σ * t))) (Ioi 0) := fun σ hσ => by
    simpa only [mul_assoc] using ikehK_mul_integrable L x (hS σ hσ)
  have hint : IntegrableOn (fun t => ikehK L x t * h t) (Ioi 0) := by
    have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have hs0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hs : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hs0, Eventually.of_forall hpos⟩
    refine integrable_of_tendsto
      (G := fun n t => ikehK L x t * h t * Real.exp (-(1 / ((n : ℝ) + 1) * t)))
      (ae_of_all _ fun t => ?_) (fun n => (hint' _ (hpos n)).aestronglyMeasurable) ?_
    · have h1 : Continuous fun σ : ℝ => ikehK L x t * h t * Real.exp (-(σ * t)) := by fun_prop
      have h2 : Tendsto (fun n : ℕ => ikehK L x t * h t * Real.exp (-(1 / ((n : ℝ) + 1) * t)))
          atTop _ := (h1.tendsto 0).comp hs0
      simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using h2
    · have h2 : ∀ n : ℕ,
          ENNReal.ofReal (∫ t in Ioi 0, ikehK L x t * h t * Real.exp (-(1 / ((n : ℝ) + 1) * t))) =
          ∫⁻ t in Ioi 0, ‖ikehK L x t * h t * Real.exp (-(1 / ((n : ℝ) + 1) * t))‖ₑ := by
        intro n
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint' _ (hpos n))]
        congr 1
        exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
          (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (ikehK_nonneg _ _ _) (h0 t (le_of_lt ht)))
            (Real.exp_pos _).le)).symm
      rw [((ENNReal.tendsto_ofReal (hD.comp hs)).congr h2).liminf_eq]
      exact ENNReal.ofReal_ne_top
  exact ⟨hint, tendsto_nhds_unique (tendsto_integral_mul_exp hint) hD⟩

private theorem ikeh_riemann {L : ℝ} (hL : 0 < L) (G : ℝ → ℂ) :
    Tendsto (fun x => ∫ τ in (-1 : ℝ)..1, ikehW L x τ * G (τ * L)) atTop (𝓝 0) := by
  have h11 : (-1 : ℝ) ≤ 1 := by norm_num
  have h1 := Real.tendsto_integral_exp_smul_cocompact
    ((Ioc (-1 : ℝ) 1).indicator fun τ => ((1 - |τ| : ℝ) : ℂ) * G (τ * L))
  have hp : 0 < L / (2 * π) := by positivity
  have h3 : Tendsto (fun x : ℝ => L / (2 * π) * x) atTop atTop := tendsto_id.const_mul_atTop hp
  have h2 : Tendsto (fun x : ℝ => -(L / (2 * π) * x)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp h3).mono_right atBot_le_cocompact
  have h4 : ∀ x τ : ℝ, 𝐞 (-(τ * -(L / (2 * π) * x))) •
      (Ioc (-1 : ℝ) 1).indicator (fun τ => ((1 - |τ| : ℝ) : ℂ) * G (τ * L)) τ =
      (Ioc (-1 : ℝ) 1).indicator (fun τ => ikehW L x τ * G (τ * L)) τ := by
    intro x τ
    by_cases hτ : τ ∈ Ioc (-1 : ℝ) 1
    · have e : 2 * π * -(τ * -(L / (2 * π) * x)) = τ * (L * x) := by
        have := Real.pi_ne_zero
        field_simp
      rw [indicator_of_mem hτ, indicator_of_mem hτ, Circle.smul_def, smul_eq_mul,
        Real.fourierChar_apply, e, ikehW]
      ring
    · rw [indicator_of_notMem hτ, indicator_of_notMem hτ, smul_zero]
  have h5 : ∀ x : ℝ, (∫ τ, 𝐞 (-(τ * -(L / (2 * π) * x))) •
      (Ioc (-1 : ℝ) 1).indicator (fun τ => ((1 - |τ| : ℝ) : ℂ) * G (τ * L)) τ) =
      ∫ τ in (-1 : ℝ)..1, ikehW L x τ * G (τ * L) := by
    intro x
    rw [intervalIntegral.integral_of_le h11, ← integral_indicator measurableSet_Ioc]
    exact integral_congr_ae (ae_of_all _ (h4 x))
  exact (h1.comp h2).congr h5

private theorem ikeh_core {h : ℝ → ℝ} (h0 : ∀ t, 0 ≤ t → 0 ≤ h t)
    (hmon : ∀ x t, 0 ≤ x → x ≤ t → Real.exp (-(t - x)) * h x ≤ h t) {c : ℝ}
    (hS : ∀ σ : ℝ, 0 < σ → IntegrableOn (fun t => h t * Real.exp (-(σ * t))) (Ioi 0))
    (hG : ∀ L : ℝ, 0 < L → ∃ G, TendstoUniformlyOn (ikehPhi h c) G (𝓝[>] 0) (Icc (-L) L)) :
    Tendsto h atTop (𝓝 c) := by
  refine ikeh_tauber h0 hmon (fun L hL x => ?_) fun L hL => ?_
  · obtain ⟨G, hG⟩ := hG L hL
    exact (ikeh_step h0 c hS hL hG x).1
  · obtain ⟨G, hG⟩ := hG L hL
    have h1 := ((tendsto_setIntegral_ikehK hL).const_mul c).add
      ((Complex.continuous_re.tendsto _).comp (ikeh_riemann hL G))
    rw [Complex.zero_re, add_zero] at h1
    exact h1.congr fun x => (ikeh_step h0 c hS hL hG x).2.symm

/-! ## The theorem -/

private theorem norm_mul_cexp_neg (S : ℝ → ℝ) (s : ℂ) {t : ℝ} (ht : 0 ≤ S t) :
    ‖(S t : ℂ) * Complex.exp (-s * t)‖ = S t * Real.exp (-(s.re * t)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_exp, neg_mul,
    Complex.neg_re, Complex.re_mul_ofReal]

private theorem ikeh_integrableOn {S : ℝ → ℝ} (hS : MonotoneOn S (Ici 0))
    (h0 : ∀ t, 0 ≤ t → 0 ≤ S t) {σ : ℝ} {z : ℂ}
    (hf : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (S t : ℂ) * Complex.exp (-(σ : ℂ) * t)) atTop
      (𝓝 z)) : IntegrableOn (fun t => S t * Real.exp (-(σ * t))) (Ioi 0) := by
  have hc : Continuous fun t : ℝ => Real.exp (-(σ * t)) := by fun_prop
  have h2 : ∀ T : ℝ, 0 ≤ T → (∫ t in (0 : ℝ)..T, (S t : ℂ) * Complex.exp (-(σ : ℂ) * t)).re =
      ∫ t in (0 : ℝ)..T, ‖S t * Real.exp (-(σ * t))‖ := by
    intro T hT
    have h3 : ∫ t in (0 : ℝ)..T, (S t : ℂ) * Complex.exp (-(σ : ℂ) * t) =
        ((∫ t in (0 : ℝ)..T, S t * Real.exp (-(σ * t)) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, neg_mul]
    rw [h3, Complex.ofReal_re]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT] at ht
    exact (Real.norm_of_nonneg (mul_nonneg (h0 t ht.1) (Real.exp_pos _).le)).symm
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (l := atTop) (b := fun T : ℝ => T)
    z.re 0 (fun T => ?_) tendsto_id ?_
  · exact (((hS.mono Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc).mul_continuousOn
      hc.continuousOn isCompact_Icc).mono_set Ioc_subset_Icc_self
  · refine ((Complex.continuous_re.tendsto _).comp hf).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    exact h2 T hT

private noncomputable def ikehH (S : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (-t) * S t

private theorem ikehPhi_eq {S : ℝ → ℝ} {f : ℂ → ℂ} (c : ℝ)
    (hi : ∀ s : ℂ, 1 < s.re → IntegrableOn (fun t : ℝ => (S t : ℂ) * Complex.exp (-s * t)) (Ioi 0))
    (hf : ∀ s : ℂ, 1 < s.re → f s = ∫ t in Ioi (0 : ℝ), (S t : ℂ) * Complex.exp (-s * t)) {σ : ℝ}
    (hσ : 0 < σ) (ω : ℝ) :
    ikehPhi (ikehH S) c σ ω = f (1 + σ + ω * Complex.I) - c / (σ + ω * Complex.I) := by
  have hs : 1 < (1 + σ + ω * Complex.I : ℂ).re := by simpa using hσ
  have ha : (-(σ + ω * Complex.I) : ℂ).re < 0 := by simpa using hσ
  have hi2 := (integrableOn_exp_mul_complex_Ioi ha 0).const_mul (c : ℂ)
  have h1 : ∀ t : ℝ, ikehQ (ikehH S) c σ t * Complex.exp (-(ω * t * Complex.I)) =
      (S t : ℂ) * Complex.exp (-(1 + σ + ω * Complex.I) * t) -
        c * Complex.exp (-(σ + ω * Complex.I) * t) := by
    intro t
    have e1 : Complex.exp (-(1 + σ + ω * Complex.I) * t) =
        Complex.exp (-t) * Complex.exp (-(σ * t)) * Complex.exp (-(ω * t * Complex.I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    have e2 : Complex.exp (-(σ + ω * Complex.I) * t) =
        Complex.exp (-(σ * t)) * Complex.exp (-(ω * t * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [e1, e2, ikehQ, ikehH]
    push_cast
    ring
  rw [ikehPhi, integral_congr_ae (ae_of_all _ h1), integral_sub (hi _ hs) hi2, ← hf _ hs,
    integral_const_mul, integral_exp_mul_complex_Ioi ha, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, neg_div_neg_eq, mul_one_div]

/-- *Wiener-Ikehara theorem.* Let `S : [0, ∞) → [0, ∞)` be nondecreasing, and let
`f(s) = ∫_0^∞ S(t) e^{-st} dt` converge for `Re s > 1`. Let `c ≥ 0`. Suppose that for each `λ > 0`
the functions `τ ↦ f(1 + σ + iτ) - c/(σ + iτ)`, `σ > 0`, converge uniformly on `|τ| ≤ λ` as
`σ → 0+`. Then `e^{-t} S(t) → c` as `t → ∞`.

The integral is the limit of the integrals over `[0, T]`, as in the definition of the Laplace
transform in the text. The proof does not need the hypothesis `c ≥ 0`. -/
@[book "thm:taub-wiener-ikehara"]
theorem taub_wiener_ikehara {S : ℝ → ℝ} (hS : MonotoneOn S (Ici 0)) (h0 : ∀ t, 0 ≤ t → 0 ≤ S t)
    {f : ℂ → ℂ}
    (hf : ∀ s : ℂ, 1 < s.re →
      Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (S t : ℂ) * Complex.exp (-s * t)) atTop (𝓝 (f s)))
    {c : ℝ} (hu : ∀ l : ℝ, 0 < l → ∃ G : ℝ → ℂ, TendstoUniformlyOn
      (fun σ τ : ℝ => f (1 + σ + τ * Complex.I) - c / (σ + τ * Complex.I)) G (𝓝[>] 0)
      (Icc (-l) l)) :
    Tendsto (fun t => Real.exp (-t) * S t) atTop (𝓝 c) := by
  have hr : ∀ σ : ℝ, 1 < σ → IntegrableOn (fun t => S t * Real.exp (-(σ * t))) (Ioi 0) :=
    fun σ hσ => ikeh_integrableOn hS h0 (hf σ (by rwa [Complex.ofReal_re]))
  have hm : AEMeasurable S (volume.restrict (Ioi 0)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioi (hS.mono Ioi_subset_Ici_self)
  have hi : ∀ s : ℂ, 1 < s.re →
      IntegrableOn (fun t : ℝ => (S t : ℂ) * Complex.exp (-s * t)) (Ioi 0) := by
    intro s hs
    have hc : Continuous fun t : ℝ => Complex.exp (-s * t) := by fun_prop
    refine Integrable.mono' (hr _ hs)
      (hm.complex_ofReal.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    exact (norm_mul_cexp_neg S s (h0 t (le_of_lt ht))).le
  have hv : ∀ s : ℂ, 1 < s.re → f s = ∫ t in Ioi (0 : ℝ), (S t : ℂ) * Complex.exp (-s * t) :=
    fun s hs => tendsto_nhds_unique (hf s hs)
      (intervalIntegral_tendsto_integral_Ioi 0 (hi s hs) tendsto_id)
  refine ikeh_core (h := ikehH S) (fun t ht => mul_nonneg (Real.exp_pos _).le (h0 t ht))
    (fun x t hx hxt => ?_) (fun σ hσ => ?_) fun L hL => ?_
  · have e : Real.exp (-(t - x)) * (Real.exp (-x) * S x) = Real.exp (-t) * S x := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [ikehH, ikehH, e]
    exact mul_le_mul_of_nonneg_left (hS hx (hx.trans hxt : (0 : ℝ) ≤ t) hxt) (Real.exp_pos _).le
  · refine Integrable.congr (hr (1 + σ) (by linarith)) (ae_of_all _ fun t => ?_)
    have e : Real.exp (-((1 + σ) * t)) = Real.exp (-t) * Real.exp (-(σ * t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [ikehH, e]
    ring
  · obtain ⟨G, hG⟩ := hu L hL
    refine ⟨G, hG.congr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with σ hσ ω _
    exact (ikehPhi_eq c hi hv hσ ω).symm

/-! ## Dirichlet series -/

private theorem sum_le_of_LSeriesSummable {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ n → 0 ≤ a n) {r : ℝ}
    (hr : 0 ≤ r) (hs : LSeriesSummable (fun n => (a n : ℂ)) r) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, a k ≤
      (∑' k, ‖LSeries.term (fun n => (a n : ℂ)) r k‖) * (n : ℝ) ^ r := by
  have hs' : Summable (LSeries.term (fun n => (a n : ℂ)) r) := hs
  calc ∑ k ∈ Finset.Icc 1 n, a k
      ≤ ∑ k ∈ Finset.Icc 1 n, ‖LSeries.term (fun n => (a n : ℂ)) r k‖ * (n : ℝ) ^ r := by
        refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.1 hk
        have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk1
        have h1 : (0 : ℝ) < (k : ℝ) ^ r := Real.rpow_pos_of_pos hk0 r
        have h2 : (k : ℝ) ^ r ≤ (n : ℝ) ^ r :=
          Real.rpow_le_rpow hk0.le (Nat.cast_le.2 hkn) hr
        have h3 : 0 ≤ a k / (k : ℝ) ^ r := div_nonneg (ha k hk1) h1.le
        rw [LSeries.norm_term_eq, ite_eq_right (Nat.one_le_iff_ne_zero.1 hk1), Complex.norm_real,
          Real.norm_of_nonneg (ha k hk1), Complex.ofReal_re]
        calc a k = a k / (k : ℝ) ^ r * (k : ℝ) ^ r := (div_mul_cancel₀ _ h1.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 h3
    _ = (∑ k ∈ Finset.Icc 1 n, ‖LSeries.term (fun n => (a n : ℂ)) r k‖) * (n : ℝ) ^ r :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (hs'.norm.sum_le_tsum _ fun _ _ => norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) r)

/-- The sum `S(t) = ∑_{n ≤ e^t} a_n`. -/
private noncomputable def ikehSum (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n

private theorem monotone_ikehSum {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ n → 0 ≤ a n) :
    Monotone (ikehSum a) := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.floor_le_floor (Real.exp_le_exp.2 h)))
    fun n hn _ => ha n (Finset.mem_Icc.1 hn).1

private theorem ikehSum_nonneg {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ n → 0 ≤ a n) (t : ℝ) :
    0 ≤ ikehSum a t := Finset.sum_nonneg fun n hn => ha n (Finset.mem_Icc.1 hn).1

private theorem integrableOn_ikehSum {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ n → 0 ≤ a n) {r : ℝ} (hr : 0 ≤ r)
    (hs : LSeriesSummable (fun n => (a n : ℂ)) r) {s : ℂ} (hrs : r < s.re) :
    IntegrableOn (fun t : ℝ => (ikehSum a t : ℂ) * Complex.exp (-s * t)) (Ioi 0) := by
  have hc : Continuous fun t : ℝ => Complex.exp (-s * t) := by fun_prop
  have hC : 0 ≤ ∑' k, ‖LSeries.term (fun n => (a n : ℂ)) r k‖ := tsum_nonneg fun _ => norm_nonneg _
  refine Integrable.mono' (Integrable.const_mul (integrableOn_exp_neg_mul (sub_pos.2 hrs))
    (∑' k, ‖LSeries.term (fun n => (a n : ℂ)) r k‖))
    ((monotone_ikehSum ha).measurable.complex_ofReal.aestronglyMeasurable.mul
      hc.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  rw [norm_mul_cexp_neg (ikehSum a) s (ikehSum_nonneg ha t)]
  have h1 : (⌊Real.exp t⌋₊ : ℝ) ^ r ≤ Real.exp (r * t) := by
    rw [mul_comm r t, Real.exp_mul]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos t).le) hr
  have h2 : ikehSum a t ≤
      (∑' k, ‖LSeries.term (fun n => (a n : ℂ)) r k‖) * Real.exp (r * t) :=
    (sum_le_of_LSeriesSummable ha hr hs _).trans (mul_le_mul_of_nonneg_left h1 hC)
  have e : Real.exp (r * t) * Real.exp (-(s.re * t)) = Real.exp (-((s.re - r) * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc ikehSum a t * Real.exp (-(s.re * t))
      ≤ (∑' k, ‖LSeries.term (fun n => (a n : ℂ)) r k‖) * Real.exp (r * t) *
          Real.exp (-(s.re * t)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, e]

private theorem integral_ikehSum {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ n → 0 ≤ a n) {r : ℝ} (hr : 0 ≤ r)
    (hs : LSeriesSummable (fun n => (a n : ℂ)) r) {s : ℂ} (hrs : r < s.re)
    (hss : LSeriesSummable (fun n => (a n : ℂ)) s) :
    ∫ t in Ioi (0 : ℝ), (ikehSum a t : ℂ) * Complex.exp (-s * t) =
      LSeries (fun n => (a n : ℂ)) s / s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [Complex.zero_re] at hrs
    linarith
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (a k : ℂ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ r := by
    refine Asymptotics.IsBigO.of_bound (∑' k, ‖LSeries.term (fun n => (a n : ℂ)) r k‖)
      (Eventually.of_forall fun n => ?_)
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun k hk => ha k (Finset.mem_Icc.1 hk).1),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)]
    exact sum_le_of_LSeriesSummable ha hr hs n
  have h1 := LSeries_eq_mul_integral _ hr hrs hss hO
  have h2 := integral_comp_exp_Ioi (fun t : ℝ =>
    (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (a k : ℂ)) * (t : ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at h2
  rw [h1, mul_div_cancel_left₀ _ hs0, ← h2]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have h3 : ((Real.exp t : ℝ) : ℂ) ^ (-(s + 1)) = Complex.exp (-t) * Complex.exp (-s * t) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'),
      ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, ← Complex.exp_add]
    congr 1
    ring
  have h4 : ((Real.exp t : ℝ) : ℂ) * Complex.exp (-t) = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp only [ikehSum, h3, Complex.real_smul, Complex.ofReal_sum]
  linear_combination
    (-((∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, (a k : ℂ)) * Complex.exp (-s * t))) * h4

/-- The number `c` in the corollary is real and not negative. -/
private theorem ikeh_const {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ n → 0 ≤ a n) {c : ℂ} {H : ℂ → ℂ}
    (hH : ContinuousOn H {s | 1 ≤ s.re})
    (hF : ∀ s : ℂ, 1 < s.re → H s = LSeries (fun n => (a n : ℂ)) s - c / (s - 1)) :
    0 ≤ c.re ∧ c.im = 0 := by
  have h1 : Tendsto (fun ε : ℝ => (1 + ε : ℂ)) (𝓝[>] 0) (𝓝[{s | 1 ≤ s.re}] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Continuous fun ε : ℝ => (1 + ε : ℂ) := by fun_prop
      have h3 : Tendsto (fun ε : ℝ => (1 + ε : ℂ)) (𝓝[>] 0) _ :=
        (h2.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa only [Complex.ofReal_zero, add_zero] using h3
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have h4 : (0 : ℝ) < ε := hε
      simpa using h4.le
  have h5 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) _ :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [Complex.ofReal_zero] using h3
  have h6 : Tendsto (fun ε : ℝ => (ε : ℂ) * H (1 + ε) + c) (𝓝[>] 0) (𝓝 (0 * H 1 + c)) :=
    (h5.mul ((hH 1 (by simp)).tendsto.comp h1)).add_const c
  rw [zero_mul, zero_add] at h6
  have h7 : ∀ ε : ℝ, 0 < ε → (ε : ℂ) * H (1 + ε) + c =
      ((ε * ∑' n, if n = 0 then 0 else a n / (n : ℝ) ^ (1 + ε) : ℝ) : ℂ) := by
    intro ε hε
    have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
    have h8 : LSeries (fun n => (a n : ℂ)) (1 + ε) =
        ((∑' n, if n = 0 then 0 else a n / (n : ℝ) ^ (1 + ε) : ℝ) : ℂ) := by
      rw [LSeries, Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      rw [LSeries.term_def]
      split_ifs with hn
      · rw [Complex.ofReal_zero]
      · rw [Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n)]
        push_cast
        rfl
    rw [hF _ (by simpa using hε), h8, add_sub_cancel_left, mul_sub, mul_div_cancel₀ _ hε0,
      sub_add_cancel, Complex.ofReal_mul]
  have hcl : IsClosed {z : ℂ | 0 ≤ z.re ∧ z.im = 0} :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  refine hcl.mem_of_tendsto h6 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  rw [h7 ε hε']
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re]
  refine mul_nonneg hε'.le (tsum_nonneg fun n => ?_)
  split_ifs with hn
  · exact le_rfl
  · exact div_nonneg (ha n (Nat.one_le_iff_ne_zero.2 hn)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- *The form for Dirichlet series.* Let `a_n ≥ 0` for `n ≥ 1`, let `F(s) = ∑_{n ≥ 1} a_n n^{-s}`
converge for `Re s > 1`, and let `c` be a number such that `F(s) - c/(s - 1)` extends to a
continuous function `H` on `Re s ≥ 1`. Then `c ≥ 0` and `(1/x) ∑_{n ≤ x} a_n → c` as `x → ∞`.

The number `c` is a complex number here, and the conclusion says that it is a real number `r ≥ 0`.
For `a_n ≥ 0` the convergence for `Re s > 1` is absolute, and `LSeriesSummable` says this. -/
@[book "cor:taub-ikehara-dirichlet"]
theorem taub_ikehara_dirichlet {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ n → 0 ≤ a n)
    (hs : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (a n : ℂ)) s) {c : ℂ} {H : ℂ → ℂ}
    (hH : ContinuousOn H {s | 1 ≤ s.re})
    (hF : ∀ s : ℂ, 1 < s.re → H s = LSeries (fun n => (a n : ℂ)) s - c / (s - 1)) :
    ∃ r : ℝ, 0 ≤ r ∧ c = r ∧
      Tendsto (fun x : ℝ => 1 / x * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) atTop (𝓝 r) := by
  obtain ⟨hc0, hc1⟩ := ikeh_const ha hH hF
  have hc : c = (c.re : ℂ) := Complex.ext (Complex.ofReal_re _).symm
    (by rw [hc1, Complex.ofReal_im])
  refine ⟨c.re, hc0, hc, ?_⟩
  have hW : ContinuousOn (fun p : ℝ × ℝ => (H (1 + p.1 + p.2 * Complex.I) - c) /
      (1 + p.1 + p.2 * Complex.I)) (Ici 0 ×ˢ univ) := by
    have h1 : Continuous fun p : ℝ × ℝ => (1 + p.1 + p.2 * Complex.I : ℂ) := by fun_prop
    have h2 : MapsTo (fun p : ℝ × ℝ => (1 + p.1 + p.2 * Complex.I : ℂ)) (Ici 0 ×ˢ univ)
        {s | 1 ≤ s.re} := by
      intro p hp
      have h3 : (0 : ℝ) ≤ p.1 := hp.1
      simpa using h3
    refine ((hH.comp h1.continuousOn h2).sub continuousOn_const).div h1.continuousOn
      fun p hp h4 => ?_
    have h5 : (1 : ℝ) ≤ (1 + p.1 + p.2 * Complex.I : ℂ).re := h2 hp
    rw [h4, Complex.zero_re] at h5
    linarith
  have hS := taub_wiener_ikehara (S := ikehSum a) ((monotone_ikehSum ha).monotoneOn _)
    (fun t _ => ikehSum_nonneg ha t) (f := fun s => LSeries (fun n => (a n : ℂ)) s / s)
    (c := c.re) (fun s hs1 => ?_) fun l hl => ?_
  · have h1 : Tendsto (fun x : ℝ => Real.exp (-Real.log x) * ikehSum a (Real.log x)) atTop
        (𝓝 c.re) := hS.comp Real.tendsto_log_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [ikehSum, Real.exp_neg, Real.exp_log hx, one_div]
  · have hr1 : 1 < (1 + s.re) / 2 := by linarith
    have hr2 : (1 + s.re) / 2 < s.re := by linarith
    have hr0 : (0 : ℝ) ≤ (1 + s.re) / 2 := by linarith
    have hrs := hs (((1 + s.re) / 2 : ℝ) : ℂ) (by rwa [Complex.ofReal_re])
    rw [← integral_ikehSum ha hr0 hrs hr2 (hs s hs1)]
    exact intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_ikehSum ha hr0 hrs hr2) tendsto_id
  · refine ⟨fun τ => (H (1 + (0 : ℝ) + τ * Complex.I) - c) / (1 + (0 : ℝ) + τ * Complex.I), ?_⟩
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-l) l) := isCompact_Icc.prod isCompact_Icc
    have hu := hK.uniformContinuousOn_of_continuous
      (hW.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))
    rw [Metric.uniformContinuousOn_iff] at hu
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hu⟩ := hu ε hε
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with σ hσ τ hτ
    have hσ1 : σ < 1 := hσ.2.trans_le (min_le_right _ _)
    have hσδ : σ < δ := hσ.2.trans_le (min_le_left _ _)
    have h1 := hu (0, τ) ⟨⟨le_rfl, zero_le_one⟩, hτ⟩ (σ, τ) ⟨⟨hσ.1.le, hσ1.le⟩, hτ⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, zero_sub, abs_neg,
        abs_of_pos hσ.1]
      exact hσδ)
    have hre : 1 < (1 + σ + τ * Complex.I : ℂ).re := by simpa using hσ.1
    have hz1 : (1 + σ + τ * Complex.I : ℂ) ≠ 0 := by
      intro h2
      rw [h2, Complex.zero_re] at hre
      linarith
    have hz2 : (σ + τ * Complex.I : ℂ) ≠ 0 := by
      intro h2
      rw [add_assoc, h2, add_zero, Complex.one_re] at hre
      exact lt_irrefl _ hre
    have h3 : LSeries (fun n => (a n : ℂ)) (1 + σ + τ * Complex.I) / (1 + σ + τ * Complex.I) -
        c.re / (σ + τ * Complex.I) =
        (H (1 + σ + τ * Complex.I) - c) / (1 + σ + τ * Complex.I) := by
      have h4 : (1 + σ + τ * Complex.I : ℂ) - 1 = σ + τ * Complex.I := by ring
      rw [hF _ hre, h4, ← hc]
      field_simp
      ring
    rw [h3]
    exact h1

/-! ## The Möbius function -/

private theorem continuousOn_update_one {f : ℂ → ℂ} {l : ℂ} (h1 : Tendsto f (𝓝[≠] 1) (𝓝 l))
    (h2 : ∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → ContinuousAt f s) :
    ContinuousOn (Function.update f 1 l) {s | 1 ≤ s.re} := by
  intro s hs
  refine ContinuousAt.continuousWithinAt ?_
  rcases eq_or_ne s 1 with rfl | hne
  · exact continuousAt_update_same.2 h1
  · exact (continuousAt_update_of_ne hne).2 (h2 s hs hne)

/-- The function `ζ(s) - 1 / (s - 1)` with its limit at `1`. -/
private noncomputable def mobA : ℂ → ℂ :=
  Function.update (fun s : ℂ => riemannZeta s - 1 / (s - 1)) 1 Real.eulerMascheroniConstant

/-- The function `1 / ζ(s)` with its limit at `1`. -/
private noncomputable def mobB : ℂ → ℂ :=
  Function.update (fun s : ℂ => (riemannZeta s)⁻¹) 1 0

/-- The continuous function on `Re s ≥ 1` for the coefficients `1 + μ(n)`. -/
private noncomputable def mobH (s : ℂ) : ℂ :=
  mobA s + mobB s

private theorem tendsto_inv_riemannZeta_one :
    Tendsto (fun s : ℂ => (riemannZeta s)⁻¹) (𝓝[≠] 1) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
    have h2 : Continuous fun s : ℂ => s - 1 := continuous_id.sub continuous_const
    have h3 : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 (1 - 1)) :=
      (h2.tendsto 1).mono_left nhdsWithin_le_nhds
    rwa [sub_self] at h3
  have h4 := h1.mul (riemannZeta_residue_one.inv₀ one_ne_zero)
  rw [zero_mul] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 hs), one_mul]

private theorem continuousAt_zeta {s : ℂ} (hne : s ≠ 1) : ContinuousAt riemannZeta s :=
  (differentiableAt_riemannZeta hne).continuousAt

private theorem continuousOn_mobA : ContinuousOn mobA {s : ℂ | 1 ≤ s.re} := by
  have hc : Continuous fun s : ℂ => s - 1 := by fun_prop
  have hsub : ∀ s : ℂ, s ≠ 1 → ContinuousAt (fun s : ℂ => 1 / (s - 1)) s := fun s hne =>
    ContinuousAt.div₀ (f := fun _ : ℂ => (1 : ℂ)) (g := fun s : ℂ => s - 1) continuousAt_const
      hc.continuousAt (sub_ne_zero.2 hne)
  refine continuousOn_update_one tendsto_riemannZeta_sub_one_div fun s _ hne => ?_
  exact (continuousAt_zeta hne).fun_sub (hsub s hne)

private theorem continuousOn_mobB : ContinuousOn mobB {s : ℂ | 1 ≤ s.re} := by
  refine continuousOn_update_one tendsto_inv_riemannZeta_one fun s hs hne => ?_
  exact (continuousAt_zeta hne).fun_inv₀ (riemannZeta_ne_zero_of_one_le_re hs)

private theorem continuousOn_mobH : ContinuousOn mobH {s : ℂ | 1 ≤ s.re} :=
  continuousOn_mobA.fun_add continuousOn_mobB

private theorem mob_coeff : (fun n : ℕ => ((1 + (μ n : ℝ) : ℝ) : ℂ)) =
    (1 : ℕ → ℂ) + fun n => ((μ n : ℤ) : ℂ) := by
  funext n
  simp

private theorem lSeriesSummable_mob {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => ((1 + (μ n : ℝ) : ℝ) : ℂ)) s := by
  rw [mob_coeff]
  exact (LSeriesSummable_one_iff.2 hs).add (ArithmeticFunction.LSeriesSummable_moebius_iff.2 hs)

private theorem mobH_eq {s : ℂ} (hs : 1 < s.re) :
    mobH s = LSeries (fun n : ℕ => ((1 + (μ n : ℝ) : ℝ) : ℂ)) s - 1 / (s - 1) := by
  have hne : s ≠ 1 := by
    rintro rfl
    rw [Complex.one_re] at hs
    exact lt_irrefl _ hs
  have h1 : LSeries (fun n => ((μ n : ℤ) : ℂ)) s = (riemannZeta s)⁻¹ := by
    have h2 := LSeries_one_mul_Lseries_moebius hs
    rw [LSeries_one_eq_riemannZeta hs] at h2
    exact eq_inv_of_mul_eq_one_right h2
  rw [mob_coeff, LSeries_add (LSeriesSummable_one_iff.2 hs)
    (ArithmeticFunction.LSeriesSummable_moebius_iff.2 hs), LSeries_one_eq_riemannZeta hs, h1,
    mobH, mobA, mobB, Function.update_of_ne hne, Function.update_of_ne hne]
  ring

/-- *The sum of the Möbius function.* Let `M(x) = ∑_{n ≤ x} μ(n)`. Then `M(x)/x → 0` as
`x → ∞`. -/
@[book "prop:taub-mobius"]
theorem taub_mobius :
    Tendsto (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ)) / x) atTop (𝓝 0) := by
  have h0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ 1 + (μ n : ℝ) := fun n _ => by
    have h1 : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    linarith [(abs_le.1 h1).1]
  obtain ⟨r, -, hr, h5⟩ := taub_ikehara_dirichlet (a := fun n => 1 + (μ n : ℝ)) (c := 1) h0
    (fun _ hs => lSeriesSummable_mob hs) continuousOn_mobH fun _ hs => mobH_eq hs
  have hr1 : r = 1 := by exact_mod_cast hr.symm
  rw [hr1] at h5
  have h6 := h5.sub (tendsto_nat_floor_div_atTop (R := ℝ))
  rw [sub_self] at h6
  refine h6.congr fun x => ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    mul_one]
  ring

end Math3.N23
