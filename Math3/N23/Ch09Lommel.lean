/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Math3.N23.Ch09Bessel
import Math3.Core

/-!
# N23 Chapter 9: Lommel's integrals

The function `F_ν(z) = ∑ (-1)^m (z/2)^(2m) / (m! Γ(ν + m + 1))` is the entire function with
`J_ν(z) = (z/2)^ν F_ν(z)`. The integrals of `r^(2ν+1) F_ν(α r) F_ν(β r)` over `(0, 1)` show that all
zeros of `F_ν` are real and simple when `ν > -1`.
-/

namespace Math3.N23

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate Nat

/-! ## The entire function -/

/-- The entire function `F_ν` with `J_ν(z) = (z/2)^ν F_ν(z)`. -/
noncomputable def besselCore (ν z : ℂ) : ℂ := regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2)

theorem besselJ_eq_core (ν z : ℂ) : besselJ ν z = (z / 2) ^ ν * besselCore ν z := rfl

theorem besselCore_neg (ν z : ℂ) : besselCore ν (-z) = besselCore ν z := by
  rw [besselCore, besselCore, neg_div, neg_sq]

theorem hasDerivAt_besselCore (ν z : ℂ) :
    HasDerivAt (besselCore ν) (-(z / 2) * besselCore (ν + 1) z) z := by
  have h0 : HasDerivAt (fun x : ℂ => x / 2) (1 / 2) z := (hasDerivAt_id' z).div_const 2
  have h2 : HasDerivAt (fun x : ℂ => -(x / 2) ^ 2) (-(z / 2)) z := by
    refine (h0.fun_pow 2).fun_neg.congr_deriv ?_
    norm_num
    ring
  have h3 := (hasDerivAt_regularizedHGFun_zero_singleton (ν + 1) (-(z / 2) ^ 2)).comp z h2
  exact h3.congr_deriv (mul_comm _ _)

theorem continuous_besselCore (ν : ℂ) : Continuous (besselCore ν) :=
  continuous_iff_continuousAt.2 fun z => (hasDerivAt_besselCore ν z).continuousAt

/-- The recurrence for the order. -/
theorem besselCore_rec (ν z : ℂ) :
    (z / 2) ^ 2 * besselCore (ν + 1 + 1) z = (ν + 1) * besselCore (ν + 1) z - besselCore ν z := by
  have h := regularizedHGFun_zero_singleton_eq_mul_add_mul (ν + 1) (-(z / 2) ^ 2)
  rw [show ν + 1 + 2 = ν + 1 + 1 + 1 by ring] at h
  simp only [besselCore]
  linear_combination h

theorem besselCore_eq_tsum (ν z : ℂ) :
    besselCore ν z = ∑' n : ℕ, (-(z / 2) ^ 2) ^ n * ((n ! : ℂ)⁻¹ * (Gamma (ν + 1 + n))⁻¹) := by
  rw [besselCore, regularizedHGFun, FormalMultilinearSeries.sum]
  refine tsum_congr fun n => ?_
  simp [regularizedHGFunCoeff, mul_comm]

theorem summable_besselCore (ν z : ℂ) :
    Summable fun n : ℕ => (-(z / 2) ^ 2) ^ n * ((n ! : ℂ)⁻¹ * (Gamma (ν + 1 + n))⁻¹) := by
  refine (summable_pow_mul_regularizedHGFunCoeff_zero (b := {ν + 1}) (-(z / 2) ^ 2)).congr
    fun n => ?_
  simp [regularizedHGFunCoeff, mul_comm]

/-- For a real order the function commutes with the conjugation. -/
theorem besselCore_conj (ν : ℝ) (z : ℂ) : besselCore ν (conj z) = conj (besselCore ν z) := by
  rw [besselCore_eq_tsum, besselCore_eq_tsum, conj_tsum]
  refine tsum_congr fun n => ?_
  have h : (ν : ℂ) + 1 + n = conj ((ν : ℂ) + 1 + n) := by simp
  rw [map_mul, map_pow, map_mul, map_inv₀, map_inv₀, ← Gamma_conj, ← h]
  have h2 : conj (2 : ℂ) = 2 := conj_eq_iff_im.2 (by simp)
  have h3 : conj (-(z / 2) ^ 2) = -(conj z / 2) ^ 2 := by
    rw [map_neg, map_pow, map_div₀, h2]
  rw [h3, map_natCast]

/-- At `z = iy` the function is positive. -/
theorem besselCore_I_mul_ne_zero {ν : ℝ} (hν : -1 < ν) (y : ℝ) : besselCore ν (y * I) ≠ 0 := by
  have h1 : -((y : ℂ) * I / 2) ^ 2 = ((y ^ 2 / 4 : ℝ) : ℂ) := by
    rw [div_pow, mul_pow, I_sq]
    push_cast
    ring
  have hterm (n : ℕ) : (((y ^ 2 / 4) ^ n * ((n ! : ℝ)⁻¹ * (Real.Gamma (ν + 1 + n))⁻¹) : ℝ) : ℂ) =
      (-((y : ℂ) * I / 2) ^ 2) ^ n * ((n ! : ℂ)⁻¹ * (Gamma (ν + 1 + n))⁻¹) := by
    rw [h1]
    push_cast [← Gamma_ofReal]
    rfl
  have hpos (n : ℕ) : 0 < Real.Gamma (ν + 1 + n) := by
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    exact Real.Gamma_pos_of_pos (by linarith)
  have hs : Summable fun n : ℕ =>
      (y ^ 2 / 4) ^ n * ((n ! : ℝ)⁻¹ * (Real.Gamma (ν + 1 + n))⁻¹) := by
    rw [← summable_ofReal]
    exact (summable_besselCore ν (y * I)).congr fun n => (hterm n).symm
  have h3 : 0 < ∑' n : ℕ, (y ^ 2 / 4) ^ n * ((n ! : ℝ)⁻¹ * (Real.Gamma (ν + 1 + n))⁻¹) := by
    refine hs.tsum_pos (fun n => ?_) 0 ?_
    · have h4 := (hpos n).le
      positivity
    · have h4 := hpos 0
      rw [pow_zero, one_mul]
      positivity
  rw [besselCore_eq_tsum, ← tsum_congr hterm, ← ofReal_tsum]
  exact ofReal_ne_zero.2 h3.ne'

theorem besselCore_zero_ne_zero {ν : ℝ} (hν : -1 < ν) : besselCore ν 0 ≠ 0 := by
  simpa using besselCore_I_mul_ne_zero hν 0

/-! ## The derivatives in the variable of integration -/

theorem hasDerivAt_core_mul (ν α : ℂ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => besselCore ν (α * r))
      (-(α ^ 2 * r / 2) * besselCore (ν + 1) (α * r)) r := by
  have h1 : HasDerivAt (fun r : ℝ => α * (r : ℂ)) (α * 1) r :=
    ((hasDerivAt_id' r).ofReal_comp).const_mul α
  refine ((hasDerivAt_besselCore ν (α * r)).comp r h1).congr_deriv ?_
  ring

theorem hasDerivAt_ofReal_rpow (p : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => ((r ^ (p + 1) : ℝ) : ℂ))
      (((p + 1 : ℝ) : ℂ) * ((r ^ p : ℝ) : ℂ)) r := by
  have h := (Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl hr.ne')).ofReal_comp
  rwa [add_sub_cancel_right, ofReal_mul] at h

theorem ofReal_rpow_add_one (p : ℝ) {r : ℝ} (hr : 0 < r) :
    ((r ^ (p + 1) : ℝ) : ℂ) = ((r ^ p : ℝ) : ℂ) * r := by
  rw [Real.rpow_add_one hr.ne', ofReal_mul]

/-- The derivative of `r^(2ν+2) F_{ν+1}(α r)` is `2 r^(2ν+1) F_ν(α r)`. -/
theorem hasDerivAt_rpow_mul_core (ν : ℝ) (α : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => ((r ^ (2 * ν + 1 + 1) : ℝ) : ℂ) * besselCore (ν + 1) (α * r))
      (2 * ((r ^ (2 * ν + 1) : ℝ) : ℂ) * besselCore ν (α * r)) r := by
  refine ((hasDerivAt_ofReal_rpow (2 * ν + 1) hr).fun_mul
    (hasDerivAt_core_mul (ν + 1) α r)).congr_deriv ?_
  have h := besselCore_rec ν (α * r)
  rw [ofReal_rpow_add_one (2 * ν + 1) hr]
  push_cast
  linear_combination -2 * ((r ^ (2 * ν + 1) : ℝ) : ℂ) * h

theorem continuous_core_mul (ν α : ℂ) : Continuous fun r : ℝ => besselCore ν (α * r) :=
  (continuous_besselCore ν).comp (continuous_const.mul continuous_ofReal)

theorem continuous_ofReal_rpow_const {p : ℝ} (hp : 0 ≤ p) :
    Continuous fun r : ℝ => ((r ^ p : ℝ) : ℂ) :=
  continuous_ofReal.comp (Real.continuous_rpow_const hp)

theorem intervalIntegrable_rpow_mul_core {ν : ℝ} (hν : -1 < ν) {g : ℝ → ℂ} (hg : Continuous g) :
    IntervalIntegrable (fun r : ℝ => ((r ^ (2 * ν + 1) : ℝ) : ℂ) * g r) volume 0 1 := by
  have h1 : IntervalIntegrable (fun r : ℝ => r ^ (2 * ν + 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntervalIntegrable (fun r : ℝ => ((r ^ (2 * ν + 1) : ℝ) : ℂ)) volume 0 1 :=
    ⟨h1.1.ofReal, h1.2.ofReal⟩
  exact h2.mul_continuousOn hg.continuousOn

/-! ## Lommel's integrals at zeros -/

/-- The integral for two zeros. -/
theorem lommel_two {ν : ℝ} (hν : -1 < ν) {α β : ℂ} (hα : besselCore ν α = 0)
    (hβ : besselCore ν β = 0) :
    (α ^ 2 - β ^ 2) * ∫ r in (0 : ℝ)..1,
      ((r ^ (2 * ν + 1) : ℝ) : ℂ) * (besselCore ν (α * r) * besselCore ν (β * r)) = 0 := by
  have hp : 0 < 2 * ν + 1 + 1 := by linarith
  set U : ℂ → ℝ → ℂ := fun α r =>
    ((r ^ (2 * ν + 1 + 1) : ℝ) : ℂ) * besselCore (ν + 1) (α * r) with hU
  have hUc (α : ℂ) : Continuous (U α) :=
    (continuous_ofReal_rpow_const hp.le).mul (continuous_core_mul _ α)
  set Φ : ℝ → ℂ := fun r =>
    α ^ 2 / 2 * (U α r * besselCore ν (β * r)) - β ^ 2 / 2 * (U β r * besselCore ν (α * r)) with hΦ
  have hΦc : Continuous Φ :=
    (continuous_const.mul ((hUc α).mul (continuous_core_mul _ β))).sub
      (continuous_const.mul ((hUc β).mul (continuous_core_mul _ α)))
  have hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ ((α ^ 2 - β ^ 2) *
      (((r ^ (2 * ν + 1) : ℝ) : ℂ) * (besselCore ν (α * r) * besselCore ν (β * r)))) r := by
    intro r hr
    have h1 := ((hasDerivAt_rpow_mul_core ν α hr.1).fun_mul (hasDerivAt_core_mul ν β r)).const_mul
      (α ^ 2 / 2)
    have h2 := ((hasDerivAt_rpow_mul_core ν β hr.1).fun_mul (hasDerivAt_core_mul ν α r)).const_mul
      (β ^ 2 / 2)
    refine (h1.fun_sub h2).congr_deriv ?_
    ring
  have hi := (intervalIntegrable_rpow_mul_core hν
    ((continuous_core_mul ν α).mul (continuous_core_mul ν β))).const_mul (α ^ 2 - β ^ 2)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΦc.continuousOn hd hi
  rw [intervalIntegral.integral_const_mul] at h
  rw [h]
  simp [hΦ, hU, hα, hβ, Real.zero_rpow hp.ne']

/-- The integral of the square for one zero. -/
theorem lommel_one {ν : ℝ} (hν : -1 < ν) {α : ℂ} (hα : besselCore ν α = 0) :
    ∫ r in (0 : ℝ)..1, ((r ^ (2 * ν + 1) : ℝ) : ℂ) * (besselCore ν (α * r) * besselCore ν (α * r)) =
      1 / 2 * ((α / 2) * besselCore (ν + 1) α) ^ 2 := by
  have hp : 0 < 2 * ν + 1 + 1 := by linarith
  set P : ℝ → ℂ := fun r => besselCore ν (α * r) with hP
  set Q : ℝ → ℂ := fun r => besselCore (ν + 1) (α * r) with hQ
  set A : ℝ → ℂ := fun r => ((r ^ (2 * ν + 1 + 1) : ℝ) : ℂ) with hA
  have hPc : Continuous P := continuous_core_mul _ α
  have hQc : Continuous Q := continuous_core_mul _ α
  have hAc : Continuous A := continuous_ofReal_rpow_const hp.le
  set G : ℝ → ℂ := fun r => 1 / 2 * (A r * (P r * P r)) +
    α ^ 2 / 8 * ((r : ℂ) ^ 2 * (A r * Q r * Q r)) - ν / 2 * (A r * Q r * P r) with hG
  have hGc : Continuous G := by
    refine ((continuous_const.mul (hAc.mul (hPc.mul hPc))).add (continuous_const.mul
      ((continuous_ofReal.pow 2).mul ((hAc.mul hQc).mul hQc)))).sub
      (continuous_const.mul ((hAc.mul hQc).mul hPc))
  have hd : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt G (((r ^ (2 * ν + 1) : ℝ) : ℂ) * (P r * P r)) r := by
    intro r hr
    have dA : HasDerivAt A _ r := hasDerivAt_ofReal_rpow (2 * ν + 1) hr.1
    have dP : HasDerivAt P _ r := hasDerivAt_core_mul ν α r
    have dQ : HasDerivAt Q _ r := hasDerivAt_core_mul (ν + 1) α r
    have dU : HasDerivAt (fun r => A r * Q r) _ r := hasDerivAt_rpow_mul_core ν α hr.1
    have dr : HasDerivAt (fun r : ℝ => (r : ℂ) ^ 2) (((2 : ℕ) : ℂ) * (r : ℂ) ^ 1 * 1) r := by
      simpa using ((hasDerivAt_id' r).ofReal_comp).fun_pow 2
    have h1 := ((dA.fun_mul (dP.fun_mul dP)).const_mul (1 / 2)).fun_add
      ((dr.fun_mul (dU.fun_mul dQ)).const_mul (α ^ 2 / 8))
    have h2 := h1.fun_sub ((dU.fun_mul dP).const_mul ((ν : ℂ) / 2))
    refine h2.congr_deriv ?_
    have h := besselCore_rec ν (α * r)
    have hAr : A r = ((r ^ (2 * ν + 1) : ℝ) : ℂ) * r := ofReal_rpow_add_one _ hr.1
    rw [hAr]
    simp only [hP, hQ]
    push_cast
    linear_combination -(α ^ 2 / 4) * ((r ^ (2 * ν + 1) : ℝ) : ℂ) * (r : ℂ) ^ 2 *
      besselCore (ν + 1) (α * r) * h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hGc.continuousOn hd
    (intervalIntegrable_rpow_mul_core hν (hPc.mul hPc))
  rw [h]
  simp only [hG, hA, hP, hQ, ofReal_one, ofReal_zero, mul_one, Real.one_rpow,
    Real.zero_rpow hp.ne', hα]
  ring

/-- The integral of `r^(2ν+1) |F_ν(α r)|²` is not 0. -/
theorem integral_norm_sq_core_ne_zero {ν : ℝ} (hν : -1 < ν) (α : ℂ) :
    ∫ r in (0 : ℝ)..1, r ^ (2 * ν + 1) * ‖besselCore ν (α * r)‖ ^ 2 ≠ 0 := by
  intro h0
  have hc : Continuous fun r : ℝ => ‖besselCore ν (α * r)‖ ^ 2 :=
    (continuous_core_mul ν α).norm.pow 2
  have h1 : IntervalIntegrable (fun r : ℝ => r ^ (2 * ν + 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi := h1.mul_continuousOn hc.continuousOn
  have hnn : ∀ᵐ r : ℝ ∂volume.restrict (Ioc 0 1),
      0 ≤ r ^ (2 * ν + 1) * ‖besselCore ν (α * r)‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg (Real.rpow_nonneg hr.1.le _) (sq_nonneg _)
  have h2 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one hnn hi).1 h0
  have h3 := ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioc_self : Ioo (0 : ℝ) 1 ⊆ Ioc 0 1) h2
  have hcon : ContinuousOn (fun r : ℝ => r ^ (2 * ν + 1) * ‖besselCore ν (α * r)‖ ^ 2)
      (Ioo 0 1) := by
    refine ContinuousOn.mul (fun r hr => ?_) hc.continuousOn
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hr.1.ne')).continuousWithinAt
  have h4 := Measure.eqOn_open_of_ae_eq (μ := volume) h3 isOpen_Ioo hcon continuousOn_const
  have h5 : ∀ r ∈ Ioo (0 : ℝ) 1, besselCore ν (α * r) = 0 := by
    intro r hr
    have h6 : r ^ (2 * ν + 1) * ‖besselCore ν (α * r)‖ ^ 2 = 0 := h4 hr
    rcases mul_eq_zero.1 h6 with h7 | h7
    · exact absurd h7 (Real.rpow_pos_of_pos hr.1 _).ne'
    · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7)
  have h6 : Tendsto (fun r : ℝ => besselCore ν (α * r)) (𝓝[>] 0) (𝓝 (besselCore ν (α * (0 : ℝ)))) :=
    ((continuous_core_mul ν α).tendsto 0).mono_left nhdsWithin_le_nhds
  have h7 : Tendsto (fun r : ℝ => besselCore ν (α * r)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
    exact (h5 r hr).symm
  have h8 := tendsto_nhds_unique h6 h7
  rw [ofReal_zero, mul_zero] at h8
  exact besselCore_zero_ne_zero hν h8

/-- The integral with a zero and its conjugate. -/
theorem integral_core_conj_ne_zero {ν : ℝ} (hν : -1 < ν) (α : ℂ) :
    ∫ r in (0 : ℝ)..1, ((r ^ (2 * ν + 1) : ℝ) : ℂ) *
      (besselCore ν (α * r) * besselCore ν (conj α * r)) ≠ 0 := by
  have h1 (r : ℝ) : ((r ^ (2 * ν + 1) : ℝ) : ℂ) *
      (besselCore ν (α * r) * besselCore ν (conj α * r)) =
      ((r ^ (2 * ν + 1) * ‖besselCore ν (α * r)‖ ^ 2 : ℝ) : ℂ) := by
    have h2 : conj α * (r : ℂ) = conj (α * r) := by rw [map_mul, conj_ofReal]
    rw [h2, besselCore_conj, mul_conj']
    push_cast
    rfl
  simp only [h1]
  rw [intervalIntegral.integral_ofReal]
  exact ofReal_ne_zero.2 (integral_norm_sq_core_ne_zero hν α)

/-- All zeros of `F_ν` are real. -/
theorem im_eq_zero_of_besselCore_eq_zero {ν : ℝ} (hν : -1 < ν) {α : ℂ}
    (hα : besselCore ν α = 0) : α.im = 0 := by
  have hα' : besselCore ν (conj α) = 0 := by rw [besselCore_conj, hα, map_zero]
  have h1 := (mul_eq_zero.1 (lommel_two hν hα hα')).resolve_right (integral_core_conj_ne_zero hν α)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 h1) with h2 | h2
  · exact conj_eq_iff_im.1 h2.symm
  · have h3 : α.re = 0 := by
      have h4 := congrArg re h2
      rw [neg_re, conj_re] at h4
      linarith
    have h5 : α = (α.im : ℂ) * I := by
      apply Complex.ext <;> simp [h3]
    rw [h5] at hα
    exact absurd hα (besselCore_I_mul_ne_zero hν _)

/-- At a zero of `F_ν` the function `F_{ν+1}` is not 0. -/
theorem besselCore_add_one_ne_zero {ν : ℝ} (hν : -1 < ν) {α : ℂ} (hα : besselCore ν α = 0) :
    besselCore (ν + 1) α ≠ 0 := by
  intro h0
  have h1 := lommel_one hν hα
  have h2 : conj α = α := conj_eq_iff_im.2 (im_eq_zero_of_besselCore_eq_zero hν hα)
  have h3 := integral_core_conj_ne_zero hν α
  rw [h2, h1, h0] at h3
  simp at h3

theorem ne_zero_of_besselCore_eq_zero {ν : ℝ} (hν : -1 < ν) {α : ℂ} (hα : besselCore ν α = 0) :
    α ≠ 0 := by
  rintro rfl
  exact besselCore_zero_ne_zero hν hα

end Math3.N23
