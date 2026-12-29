/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Math3.Core

/-!
# A quadratic phase

The expansion of `∫ h(y) e^{iσxy²/2} dy` for a smooth function `h` with compact support, with an
explicit bound for the remainder. The Gaussian factor is moved to the Fourier side for complex
parameters with a positive real part, and then the parameter goes to the imaginary axis.
-/

open Complex Filter MeasureTheory Set
open scoped ContDiff FourierTransform Nat Real Topology

namespace Math3.N23

/-! ## The remainder of the exponential series on the imaginary axis -/

theorem norm_cexp_sub_sum_le_of_nonneg {c : ℂ} (hc : c.re = 0) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖cexp (c * t) - ∑ k ∈ Finset.range n, (c * t) ^ k / (k ! : ℂ)‖ ≤ (‖c‖ * t) ^ n / n ! := by
  induction n generalizing t with
  | zero =>
    have h1 : (c * t).re = 0 := by simp [hc]
    simp [Complex.norm_exp, h1]
  | succ n ih =>
    have hd : ∀ s : ℝ, HasDerivAt
        (fun s : ℝ => cexp (c * s) - ∑ k ∈ Finset.range (n + 1), (c * s) ^ k / (k ! : ℂ))
        (c * (cexp (c * s) - ∑ k ∈ Finset.range n, (c * s) ^ k / (k ! : ℂ))) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c
      have h2 : ∀ k : ℕ, HasDerivAt (fun s : ℝ => (c * (s : ℂ)) ^ (k + 1) / ((k + 1)! : ℂ))
          (c * ((c * s) ^ k / (k ! : ℂ))) s := by
        intro k
        refine ((h1.fun_pow (k + 1)).div_const _).congr_deriv ?_
        have h3 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
        have h4 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
        rw [Nat.factorial_succ, Nat.add_sub_cancel]
        push_cast
        field_simp
      have h5 : HasDerivAt (fun s : ℝ => ∑ k ∈ Finset.range n,
          (c * (s : ℂ)) ^ (k + 1) / ((k + 1)! : ℂ))
          (∑ k ∈ Finset.range n, c * ((c * s) ^ k / (k ! : ℂ))) s :=
        HasDerivAt.fun_sum fun k _ => h2 k
      have h6 : (fun s : ℝ => cexp (c * s) -
          ∑ k ∈ Finset.range (n + 1), (c * s) ^ k / (k ! : ℂ)) =
          fun s : ℝ => cexp (c * s) -
            (∑ k ∈ Finset.range n, (c * (s : ℂ)) ^ (k + 1) / ((k + 1)! : ℂ) + 1) := by
        ext s
        rw [Finset.sum_range_succ']
        simp
      rw [h6]
      refine (h1.cexp.sub (h5.add_const 1)).congr_deriv ?_
      rw [← Finset.mul_sum]
      ring
    have hcont : Continuous fun s : ℝ =>
        c * (cexp (c * s) - ∑ k ∈ Finset.range n, (c * s) ^ k / (k ! : ℂ)) := by
      fun_prop
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ => hd s) (hcont.intervalIntegrable 0 t)
    have h0 : cexp (c * (0 : ℝ)) -
        ∑ k ∈ Finset.range (n + 1), (c * (0 : ℝ)) ^ k / (k ! : ℂ) = 0 := by
      rw [Finset.sum_range_succ']
      simp
    rw [h0, sub_zero] at h1
    rw [← h1]
    have hb : Continuous fun s : ℝ => ‖c‖ * ((‖c‖ * s) ^ n / (n ! : ℝ)) := by fun_prop
    refine (intervalIntegral.norm_integral_le_of_norm_le ht
      (g := fun s : ℝ => ‖c‖ * ((‖c‖ * s) ^ n / (n ! : ℝ)))
      (Eventually.of_forall fun s hs => ?_) (hb.intervalIntegrable 0 t)).trans (le_of_eq ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ih hs.1.le) (norm_nonneg c)
    · have h2 : (fun s : ℝ => ‖c‖ * ((‖c‖ * s) ^ n / (n ! : ℝ))) =
          fun s : ℝ => ‖c‖ ^ (n + 1) / (n ! : ℝ) * s ^ n := by
        ext s
        rw [mul_pow]
        ring
      have h3 : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have h4 : (n : ℝ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      rw [h2, intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ, mul_pow]
      push_cast
      field_simp
      simp

/-- `|e^z - ∑_{k<n} z^k/k!| ≤ |z|^n/n!` if `Re z = 0`. -/
theorem norm_cexp_sub_sum_le {z : ℂ} (hz : z.re = 0) (n : ℕ) :
    ‖cexp z - ∑ k ∈ Finset.range n, z ^ k / (k ! : ℂ)‖ ≤ ‖z‖ ^ n / n ! := by
  simpa using norm_cexp_sub_sum_le_of_nonneg hz n zero_le_one

/-! ## The transform of the Gaussian factor -/

private theorem integral_mul_gaussian {h : ℝ → ℂ} (hc : Continuous h) (hi : Integrable h)
    (hF : Integrable (𝓕 h)) {b : ℂ} (hb : 0 < b.re) :
    ∫ y : ℝ, h y * cexp (-π * b * (y : ℂ) ^ 2) =
      1 / b ^ (1 / 2 : ℂ) * ∫ ξ : ℝ, 𝓕 h ξ * cexp (-π / b * (ξ : ℂ) ^ 2) := by
  have hG : Integrable fun y : ℝ => cexp (-π * b * (y : ℂ) ^ 2) := by
    have h1 : 0 < ((π : ℂ) * b).re := by
      rw [Complex.re_ofReal_mul]
      exact mul_pos Real.pi_pos hb
    simpa only [neg_mul] using integrable_cexp_neg_mul_sq h1
  have h1 : ∫ ξ : ℝ, 𝓕 (𝓕 h) ξ • cexp (-π * b * (ξ : ℂ) ^ 2) =
      ∫ x : ℝ, 𝓕 h x • 𝓕 (fun y : ℝ => cexp (-π * b * (y : ℂ) ^ 2)) x := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hF hG)
  have h2 : ∀ y : ℝ, 𝓕 (𝓕 h) (-y) = h y := by
    intro y
    rw [← Real.fourierInv_eq_fourier_neg, hc.fourierInv_fourier_eq hi hF]
  have h3 := integral_neg_eq_self
    (fun ξ : ℝ => 𝓕 (𝓕 h) ξ • cexp (-π * b * (ξ : ℂ) ^ 2)) volume
  simp only [h2, Complex.ofReal_neg, neg_sq, smul_eq_mul] at h3
  rw [h3, ← integral_const_mul]
  simp only [smul_eq_mul] at h1
  rw [h1, fourier_gaussian_pi hb]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  ring

private theorem norm_cexp_neg_pi_le {a : ℂ} (ha : 0 ≤ a.re) (y : ℝ) :
    ‖cexp (-π * a * (y : ℂ) ^ 2)‖ ≤ 1 := by
  have h1 : (-π * a * (y : ℂ) ^ 2).re = -(π * a.re * y ^ 2) := by
    rw [show -(π : ℂ) * a * (y : ℂ) ^ 2 = ((-(π * y ^ 2) : ℝ) : ℂ) * a by push_cast; ring,
      Complex.re_ofReal_mul]
    ring
  rw [Complex.norm_exp, h1, Real.exp_le_one_iff, neg_nonpos]
  have := Real.pi_pos
  positivity

private theorem tendsto_integral_gaussian_param {g : ℝ → ℂ} (hg : Integrable g) {a : ℝ → ℂ}
    {a₀ : ℂ} (ha : Tendsto a (𝓝[>] 0) (𝓝 a₀)) (ha0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ (a ε).re) :
    Tendsto (fun ε => ∫ y : ℝ, g y * cexp (-π * a ε * (y : ℂ) ^ 2)) (𝓝[>] 0)
      (𝓝 (∫ y : ℝ, g y * cexp (-π * a₀ * (y : ℂ) ^ 2))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖) ?_ ?_ hg.norm ?_
  · refine Eventually.of_forall fun ε => ?_
    have h1 : Continuous fun y : ℝ => cexp (-π * a ε * (y : ℂ) ^ 2) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2))
    exact hg.aestronglyMeasurable.mul h1.aestronglyMeasurable
  · filter_upwards [ha0] with ε hε
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_cexp_neg_pi_le hε y)
  · refine Eventually.of_forall fun y => ?_
    have h1 : Tendsto (fun ε => -(π : ℂ) * a ε * (y : ℂ) ^ 2) (𝓝[>] 0)
        (𝓝 (-(π : ℂ) * a₀ * (y : ℂ) ^ 2)) := (ha.const_mul _).mul_const _
    have h2 := (Complex.continuous_exp.tendsto _).comp h1
    exact h2.const_mul (g y)

/-- The formula of `integral_mul_gaussian` on the closed half-plane without 0. -/
private theorem integral_mul_gaussian' {h : ℝ → ℂ} (hc : Continuous h) (hi : Integrable h)
    (hF : Integrable (𝓕 h)) {w : ℂ} (hw : 0 ≤ w.re) (hw0 : w ≠ 0) :
    ∫ y : ℝ, h y * cexp (-π * w * (y : ℂ) ^ 2) =
      1 / w ^ (1 / 2 : ℂ) * ∫ ξ : ℝ, 𝓕 h ξ * cexp (-π * w⁻¹ * (ξ : ℂ) ^ 2) := by
  have hslit : w ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    rcases hw.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr fun h2 => hw0 (Complex.ext h1.symm h2)
  have ha : Tendsto (fun ε : ℝ => (ε : ℂ) + w) (𝓝[>] 0) (𝓝 w) := by
    have h1 : Continuous fun ε : ℝ => (ε : ℂ) + w := by fun_prop
    have h2 := h1.tendsto 0
    rw [Complex.ofReal_zero, zero_add] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hre : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ((ε : ℂ) + w).re := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Complex.add_re, Complex.ofReal_re]
    exact add_pos_of_pos_of_nonneg hε hw
  have h1 := tendsto_integral_gaussian_param hi ha (hre.mono fun ε h => h.le)
  have h2 := tendsto_integral_gaussian_param hF (ha.inv₀ hw0) (hre.mono fun ε h => by
    rw [Complex.inv_re]
    exact div_nonneg h.le (normSq_nonneg _))
  have h3 : Tendsto (fun ε : ℝ => 1 / ((ε : ℂ) + w) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
      (𝓝 (1 / w ^ (1 / 2 : ℂ))) := by
    refine Tendsto.div tendsto_const_nhds ?_ ?_
    · exact ((continuousAt_id.cpow continuousAt_const hslit).tendsto).comp ha
    · rw [Ne, cpow_eq_zero_iff]
      exact fun h => hw0 h.1
  refine tendsto_nhds_unique h1 ((h3.mul h2).congr' ?_)
  filter_upwards [hre] with ε hε
  rw [integral_mul_gaussian hc hi hF hε]
  simp only [div_eq_mul_inv]

/-! ## The moments of the transform -/

private theorem integral_pow_mul_fourier {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h)
    (hs : HasCompactSupport h) (j : ℕ) :
    Integrable (fun ξ : ℝ => (2 * π * I * ξ) ^ j * 𝓕 h ξ) ∧
      ∫ ξ : ℝ, (2 * π * I * ξ) ^ j * 𝓕 h ξ = iteratedDeriv j h 0 := by
  have hcs : ∀ n : ℕ, HasCompactSupport (iteratedDeriv n h) := by
    intro n
    induction n with
    | zero => simpa using hs
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  have hcont : ∀ n : ℕ, Continuous (iteratedDeriv n h) := fun n =>
    hh.continuous_iteratedDeriv n (by exact_mod_cast le_top)
  have hint : ∀ n : ℕ, Integrable (iteratedDeriv n h) := fun n =>
    (hcont n).integrable_of_hasCompactSupport (hcs n)
  have h1 : 𝓕 (iteratedDeriv j h) = fun ξ : ℝ => (2 * π * I * ξ) ^ j • 𝓕 h ξ :=
    Real.fourier_iteratedDeriv (N := ⊤) hh (fun n _ => hint n) le_top
  have h2 : Integrable (fun ξ : ℝ => (2 * π * I * ξ) ^ j * 𝓕 h ξ) := by
    have h3 : Integrable fun ξ : ℝ => ‖ξ‖ ^ j * ‖𝓕 h ξ‖ :=
      (𝓕 (hs.toSchwartzMap hh)).integrable_pow_mul volume j
    have h4 : Continuous (𝓕 h) := (𝓕 (hs.toSchwartzMap hh)).continuous
    refine (h3.const_mul ((2 * π) ^ j)).mono'
      ((by fun_prop : Continuous fun ξ : ℝ => (2 * π * I * ξ) ^ j).mul h4).aestronglyMeasurable
      (Eventually.of_forall fun ξ => le_of_eq ?_)
    rw [norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs π, abs_of_pos Real.pi_pos, mul_pow]
    ring
  refine ⟨h2, ?_⟩
  have h5 : Integrable (𝓕 (iteratedDeriv j h)) := by
    rw [h1]
    exact h2
  have h6 := congrFun ((hcont j).fourierInv_fourier_eq (hint j) h5) 0
  rw [h1, Real.fourierInv_eq'] at h6
  simpa using h6

/-! ## The expansion -/

private theorem one_div_cpow_half {σ x : ℝ} (hσ : σ = 1 ∨ σ = -1) (hx : 0 < x) :
    1 / (-(I * σ * x / (2 * π))) ^ (1 / 2 : ℂ) =
      cexp (I * σ * π / 4) * ((√(2 * π / x) : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  set L : ℝ := Real.log (x / (2 * π)) with hL
  have h1 : (x / (2 * π) : ℝ) = Real.exp L := (Real.exp_log (by positivity)).symm
  have h2 : cexp (-(σ * π / 2 : ℝ) * I) = -(I * σ) := by
    rcases hσ with rfl | rfl
    · rw [show -(((1 : ℝ) * π / 2 : ℝ) : ℂ) * I = -(π / 2 * I) by push_cast; ring, Complex.exp_neg,
        Complex.exp_pi_div_two_mul_I]
      simp
    · rw [show -(((-1 : ℝ) * π / 2 : ℝ) : ℂ) * I = π / 2 * I by push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
      simp
  have h3 : -(I * σ * x / (2 * π)) = cexp (L + -(σ * π / 2 : ℝ) * I) := by
    rw [Complex.exp_add, h2, ← Complex.ofReal_exp, ← h1]
    push_cast
    ring
  have him : ((L : ℂ) + -(σ * π / 2 : ℝ) * I).im = -(σ * π / 2) := by simp
  have h4 : Complex.log (cexp (L + -(σ * π / 2 : ℝ) * I)) = L + -(σ * π / 2 : ℝ) * I := by
    refine Complex.log_exp ?_ ?_
    · rw [him]
      rcases hσ with rfl | rfl <;> linarith
    · rw [him]
      rcases hσ with rfl | rfl <;> linarith
  have h5 : √(2 * π / x) = Real.exp (-L / 2) := by
    rw [Real.exp_half, Real.exp_neg, ← h1, inv_div]
  rw [h3, cpow_def_of_ne_zero (Complex.exp_ne_zero _), h4, h5, Complex.ofReal_exp,
    ← Complex.exp_add, one_div, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- **A quadratic phase.** Let `h : ℝ → ℂ` be smooth with compact support, and let `σ = 1` or
`σ = -1`. Then for each `N ≥ 1` and `x > 0`
`∫ h(y) e^{iσxy²/2} dy = e^{iσπ/4} √(2π/x) (∑_{k<N} (1/k!) (iσ/(2x))^k h^{(2k)}(0) + R_N)`, where
`|R_N| ≤ (1/N!) (2π²/x)^N ∫ ξ^{2N} |ĥ(ξ)| dξ` with the Fourier transform
`ĥ(ξ) = ∫ h(y) e^{-2πiyξ} dy`. -/
@[book "lem:sdpt-quadratic"]
theorem sdpt_quadratic {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ R : ℂ, ‖R‖ ≤ 1 / (N ! : ℝ) * (2 * π ^ 2 / x) ^ N * ∫ ξ : ℝ, ξ ^ (2 * N) * ‖𝓕 h ξ‖ ∧
      ∫ y : ℝ, h y * cexp (I * σ * x * (y : ℂ) ^ 2 / 2) =
        cexp (I * σ * π / 4) * ((√(2 * π / x) : ℝ) : ℂ) *
          (∑ k ∈ Finset.range N, 1 / (k ! : ℂ) * (I * σ / (2 * x)) ^ k *
            iteratedDeriv (2 * k) h 0 + R) := by
  have hpi := Real.pi_pos
  have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpi.ne'
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  have hσ2 : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ0 : (σ : ℂ) ≠ 0 := fun h => by simp [h] at hσ2
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  set z : ℝ → ℂ := fun ξ => I * σ / (2 * x) * (2 * π * I * ξ) ^ 2 with hz
  have hz' : ∀ ξ : ℝ, z ξ = ((-(2 * π ^ 2 * σ * ξ ^ 2 / x) : ℝ) : ℂ) * I := by
    intro ξ
    rw [hz]
    push_cast
    field_simp
    linear_combination (ξ : ℂ) ^ 2 * Complex.I_sq
  have hzre : ∀ ξ : ℝ, (z ξ).re = 0 := fun ξ => by
    rw [hz' ξ, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  have hzn : ∀ ξ : ℝ, ‖z ξ‖ = 2 * π ^ 2 / x * ξ ^ 2 := by
    intro ξ
    rw [hz' ξ, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      show 2 * π ^ 2 * σ * ξ ^ 2 / x = σ * (2 * π ^ 2 / x * ξ ^ 2) by ring, abs_mul, hσa, one_mul,
      abs_of_nonneg (by positivity)]
  -- the transform
  have hF : Integrable (𝓕 h) := by simpa using (integral_pow_mul_fourier hh hs 0).1
  have hFc : Continuous (𝓕 h) := (𝓕 (hs.toSchwartzMap hh)).continuous
  have hw0 : -(I * σ * x / (2 * π)) ≠ 0 :=
    neg_ne_zero.2 (div_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero hσ0) hx0)
      (mul_ne_zero two_ne_zero hpi0))
  have hwre : (-(I * σ * x / (2 * π))).re = 0 := by
    rw [show -(I * σ * x / (2 * π)) = ((-(σ * x / (2 * π)) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  have h1 := integral_mul_gaussian' hh.continuous (hh.continuous.integrable_of_hasCompactSupport hs)
    hF hwre.ge hw0
  have h2 : (fun y : ℝ => h y * cexp (-π * -(I * σ * x / (2 * π)) * (y : ℂ) ^ 2)) =
      fun y : ℝ => h y * cexp (I * σ * x * (y : ℂ) ^ 2 / 2) := by
    ext y
    congr 2
    field_simp
  have h3 : (fun ξ : ℝ => 𝓕 h ξ * cexp (-π * (-(I * σ * x / (2 * π)))⁻¹ * (ξ : ℂ) ^ 2)) =
      fun ξ : ℝ => 𝓕 h ξ * cexp (z ξ) := by
    ext ξ
    congr 2
    have h4 : (-(I * σ * x / (2 * π)))⁻¹ = 2 * π * σ * I / x := by
      refine inv_eq_of_mul_eq_one_right ?_
      field_simp
      linear_combination -(σ : ℂ) ^ 2 * Complex.I_sq + hσ2
    rw [h4, hz' ξ]
    push_cast
    ring
  rw [h2, h3, one_div_cpow_half hσ hx] at h1
  -- the terms
  have hterm : ∀ k : ℕ, Integrable (fun ξ : ℝ => 𝓕 h ξ * (z ξ ^ k / (k ! : ℂ))) ∧
      ∫ ξ : ℝ, 𝓕 h ξ * (z ξ ^ k / (k ! : ℂ)) =
        1 / (k ! : ℂ) * (I * σ / (2 * x)) ^ k * iteratedDeriv (2 * k) h 0 := by
    intro k
    obtain ⟨h5, h6⟩ := integral_pow_mul_fourier hh hs (2 * k)
    have h7 : (fun ξ : ℝ => 𝓕 h ξ * (z ξ ^ k / (k ! : ℂ))) = fun ξ : ℝ =>
        1 / (k ! : ℂ) * (I * σ / (2 * x)) ^ k * ((2 * π * I * ξ) ^ (2 * k) * 𝓕 h ξ) := by
      ext ξ
      rw [hz, pow_mul, mul_pow]
      ring
    rw [h7]
    exact ⟨h5.const_mul _, by rw [integral_const_mul, h6]⟩
  have hE : Integrable fun ξ : ℝ => 𝓕 h ξ * cexp (z ξ) := by
    refine hF.norm.mono' (hFc.mul (by
      rw [hz]
      fun_prop : Continuous fun ξ : ℝ => cexp (z ξ))).aestronglyMeasurable
      (Eventually.of_forall fun ξ => le_of_eq ?_)
    rw [norm_mul, Complex.norm_exp, hzre, Real.exp_zero, mul_one]
  have hS : Integrable fun ξ : ℝ => ∑ k ∈ Finset.range N, 𝓕 h ξ * (z ξ ^ k / (k ! : ℂ)) :=
    integrable_finsetSum _ fun k _ => (hterm k).1
  have h8 : ∫ ξ : ℝ, ∑ k ∈ Finset.range N, 𝓕 h ξ * (z ξ ^ k / (k ! : ℂ)) =
      ∑ k ∈ Finset.range N, 1 / (k ! : ℂ) * (I * σ / (2 * x)) ^ k *
        iteratedDeriv (2 * k) h 0 := by
    rw [integral_finsetSum _ fun k _ => (hterm k).1]
    exact Finset.sum_congr rfl fun k _ => (hterm k).2
  refine ⟨∫ ξ : ℝ, (𝓕 h ξ * cexp (z ξ) -
    ∑ k ∈ Finset.range N, 𝓕 h ξ * (z ξ ^ k / (k ! : ℂ))), ?_, ?_⟩
  · have h9 : Integrable fun ξ : ℝ =>
        1 / (N ! : ℝ) * (2 * π ^ 2 / x) ^ N * (ξ ^ (2 * N) * ‖𝓕 h ξ‖) := by
      refine Integrable.const_mul ?_ _
      have h10 := (𝓕 (hs.toSchwartzMap hh)).integrable_pow_mul volume (2 * N)
      refine h10.congr (Eventually.of_forall fun ξ => ?_)
      change ‖ξ‖ ^ (2 * N) * ‖𝓕 h ξ‖ = _
      rw [Real.norm_eq_abs, (even_two_mul N).pow_abs]
    refine (norm_integral_le_of_norm_le h9 (Eventually.of_forall fun ξ => ?_)).trans
      (integral_const_mul _ _).le
    rw [← Finset.mul_sum, ← mul_sub, norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_cexp_sub_sum_le (hzre ξ) N)
      (norm_nonneg _)).trans (le_of_eq ?_)
    rw [hzn, mul_pow, ← pow_mul]
    ring
  · rw [h1, integral_sub hE hS, h8, add_sub_cancel]

end Math3.N23
