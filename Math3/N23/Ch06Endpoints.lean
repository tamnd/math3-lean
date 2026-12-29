/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Math3.Core

/-!
# Saddle points, and integrals without a stationary point

The definition of a saddle point and the expansion of an oscillating integral without a stationary
point, from Chapter 6 of N23 Special Functions, Asymptotics and Approximation.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Math3.N23

/-- *Saddle point of a holomorphic function.* Let `f` be holomorphic and not constant on a region
`D`. A saddle point of `f` is a point `z₀` of `D` with `f'(z₀) = 0`.

Partial: This is the saddle point. The simple saddle point, with `f''(z₀) ≠ 0`, is left out here,
it is `IsSimpleSaddlePoint`. -/
@[book "def:sdpt-saddle"]
structure IsSaddlePoint (f : ℂ → ℂ) (D : Set ℂ) (z₀ : ℂ) : Prop where
  isOpen : IsOpen D
  isConnected : IsConnected D
  differentiableOn : DifferentiableOn ℂ f D
  not_constant : ¬∃ c, ∀ z ∈ D, f z = c
  mem : z₀ ∈ D
  deriv_eq : deriv f z₀ = 0

/-- A saddle point `z₀` is simple if `f''(z₀) ≠ 0`.

Partial: This is the simple saddle point. The definition of a saddle point is left out here, it is
`IsSaddlePoint`. -/
@[book "def:sdpt-saddle"]
structure IsSimpleSaddlePoint (f : ℂ → ℂ) (D : Set ℂ) (z₀ : ℂ) : Prop extends
    IsSaddlePoint f D z₀ where
  deriv_deriv_ne : deriv (deriv f) z₀ ≠ 0

/-! ## The expansion at the end points -/

/-- The functions `g_0 = g` and `g_{k+1} = -(g_k / φ')'` on `[a, b]`. -/
noncomputable def endpointSeq (φ : ℝ → ℝ) (g : ℝ → ℂ) (a b : ℝ) : ℕ → ℝ → ℂ
  | 0 => g
  | k + 1 => fun t => -derivWithin
      (fun s => endpointSeq φ g a b k s / ((derivWithin φ (Icc a b) s : ℝ) : ℂ)) (Icc a b) t

theorem hasDerivAt_cexp_phase {φ : ℝ → ℝ} {φ' t : ℝ} (h : HasDerivAt φ φ' t) (x : ℝ) :
    HasDerivAt (fun t => Complex.exp (Complex.I * x * φ t))
      (Complex.I * x * φ' * Complex.exp (Complex.I * x * φ t)) t := by
  refine (h.ofReal_comp.const_mul (Complex.I * x)).cexp.congr_deriv ?_
  ring

theorem norm_cexp_phase (x y : ℝ) : ‖Complex.exp (Complex.I * x * y)‖ = 1 := by
  rw [show Complex.I * x * y = ((x * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

section Endpoints

variable {φ : ℝ → ℝ} {g : ℝ → ℂ} {a b : ℝ}

theorem contDiffOn_div_derivWithin (hab : a < b) (hφ : ContDiffOn ℝ ∞ φ (Icc a b))
    (h0 : ∀ t ∈ Icc a b, derivWithin φ (Icc a b) t ≠ 0) {G : ℝ → ℂ}
    (hG : ContDiffOn ℝ ∞ G (Icc a b)) :
    ContDiffOn ℝ ∞ (fun s => G s / ((derivWithin φ (Icc a b) s : ℝ) : ℂ)) (Icc a b) := by
  have h1 := ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)).1 hφ).2
  have h2 : ContDiffOn ℝ ∞ (fun s => ((derivWithin φ (Icc a b) s : ℝ) : ℂ)) (Icc a b) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn h1
  have h3 := hG.mul (h2.inv fun t ht => Complex.ofReal_ne_zero.2 (h0 t ht))
  exact h3.congr fun t _ => div_eq_mul_inv _ _

theorem contDiffOn_endpointSeq (hab : a < b) (hφ : ContDiffOn ℝ ∞ φ (Icc a b))
    (h0 : ∀ t ∈ Icc a b, derivWithin φ (Icc a b) t ≠ 0) (hg : ContDiffOn ℝ ∞ g (Icc a b)) (k : ℕ) :
    ContDiffOn ℝ ∞ (endpointSeq φ g a b k) (Icc a b) := by
  induction k with
  | zero => exact hg
  | succ k ih =>
    exact ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)).1
      (contDiffOn_div_derivWithin hab hφ h0 ih)).2.neg

theorem endpoint_step (hab : a < b) (hφ : ContDiffOn ℝ ∞ φ (Icc a b))
    (h0 : ∀ t ∈ Icc a b, derivWithin φ (Icc a b) t ≠ 0) {G : ℝ → ℂ}
    (hG : ContDiffOn ℝ ∞ G (Icc a b)) (x : ℝ) :
    Complex.I * x * ∫ t in a..b, G t * Complex.exp (Complex.I * x * φ t) =
      (G b / ((derivWithin φ (Icc a b) b : ℝ) : ℂ) * Complex.exp (Complex.I * x * φ b) -
        G a / ((derivWithin φ (Icc a b) a : ℝ) : ℂ) * Complex.exp (Complex.I * x * φ a)) +
      ∫ t in a..b, -derivWithin (fun s => G s / ((derivWithin φ (Icc a b) s : ℝ) : ℂ))
        (Icc a b) t * Complex.exp (Complex.I * x * φ t) := by
  set q : ℝ → ℂ := fun s => G s / ((derivWithin φ (Icc a b) s : ℝ) : ℂ) with hq
  have hqs : ContDiffOn ℝ ∞ q (Icc a b) := contDiffOn_div_derivWithin hab hφ h0 hG
  obtain ⟨hqd, hqs'⟩ := (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)).1 hqs
  obtain ⟨hφd, -⟩ := (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)).1 hφ
  have he : ContinuousOn (fun t => Complex.exp (Complex.I * x * φ t)) (Icc a b) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ.continuousOn))
  have i1 : IntervalIntegrable (fun t => Complex.I * x * (G t * Complex.exp (Complex.I * x * φ t)))
      volume a b :=
    (continuousOn_const.mul (hG.continuousOn.mul he)).intervalIntegrable_of_Icc hab.le
  have i2 : IntervalIntegrable
      (fun t => -derivWithin q (Icc a b) t * Complex.exp (Complex.I * x * φ t)) volume a b :=
    (hqs'.continuousOn.neg.mul he).intervalIntegrable_of_Icc hab.le
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun t => q t * Complex.exp (Complex.I * x * φ t))
        (Complex.I * x * (G t * Complex.exp (Complex.I * x * φ t)) -
          -derivWithin q (Icc a b) t * Complex.exp (Complex.I * x * φ t)) t := by
    have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hn : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have h1 := ((hqd t ht').hasDerivWithinAt).hasDerivAt hn
    have h2 := hasDerivAt_cexp_phase (((hφd t ht').hasDerivWithinAt).hasDerivAt hn) x
    refine (h1.fun_mul h2).congr_deriv ?_
    have h3 : q t * ((derivWithin φ (Icc a b) t : ℝ) : ℂ) = G t :=
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (h0 t ht'))
    linear_combination Complex.I * x * Complex.exp (Complex.I * x * φ t) * h3
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (hqs.continuousOn.mul he) hd (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul] at h4
  exact sub_eq_iff_eq_add.1 h4

/-- *No stationary point.* Let `a < b` be real, let `φ` be real and smooth and `g` complex and
smooth on `[a, b]`, and let `φ' ≠ 0` on `[a, b]`. Put `g_0 = g` and `g_{k+1} = -(g_k / φ')'`. Then
for each `N` and each `x > 0` the integral of `g e^{ixφ}` over `[a, b]` is the sum over `k < N` of
`1/(ix)^{k+1}` times the difference of the values of `g_k/φ' e^{ixφ}` at `b` and `a`, plus
`1/(ix)^N` times the integral of `g_N e^{ixφ}`. The functions `g_k` are `endpointSeq φ g a b k`,
and the derivatives on `[a, b]` are one-sided at the end points.

Partial: This is part 1 of the proposition. Part 2 is `sdpt_endpoints_isBigO`. -/
@[book "prop:sdpt-endpoints"]
theorem sdpt_endpoints (hab : a < b) (hφ : ContDiffOn ℝ ∞ φ (Icc a b))
    (hg : ContDiffOn ℝ ∞ g (Icc a b)) (h0 : ∀ t ∈ Icc a b, derivWithin φ (Icc a b) t ≠ 0) (N : ℕ)
    {x : ℝ} (hx : 0 < x) :
    ∫ t in a..b, g t * Complex.exp (Complex.I * x * φ t) =
      ∑ k ∈ Finset.range N, 1 / (Complex.I * x) ^ (k + 1) *
        (endpointSeq φ g a b k b / ((derivWithin φ (Icc a b) b : ℝ) : ℂ) *
            Complex.exp (Complex.I * x * φ b) -
          endpointSeq φ g a b k a / ((derivWithin φ (Icc a b) a : ℝ) : ℂ) *
            Complex.exp (Complex.I * x * φ a)) +
      1 / (Complex.I * x) ^ N *
        ∫ t in a..b, endpointSeq φ g a b N t * Complex.exp (Complex.I * x * φ t) := by
  have hc : Complex.I * x ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hx.ne')
  induction N with
  | zero =>
    rw [Finset.sum_range_zero, pow_zero, div_one, one_mul, zero_add]
    rfl
  | succ N ih =>
    have h1 := endpoint_step hab hφ h0 (contDiffOn_endpointSeq hab hφ h0 hg N) x
    rw [ih, Finset.sum_range_succ, add_assoc]
    refine congrArg _ ?_
    have h2 (J : ℂ) : 1 / (Complex.I * x) ^ N * J =
        1 / (Complex.I * x) ^ (N + 1) * (Complex.I * x * J) := by
      rw [pow_succ, one_div, one_div, mul_inv, mul_assoc ((Complex.I * (x : ℂ)) ^ N)⁻¹,
        inv_mul_cancel_left₀ hc]
    rw [h2, h1, mul_add]
    rfl

end Endpoints

/-! ## A smooth function with compact support -/

theorem contDiff_div_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G)
    (h0 : ∀ t ∈ tsupport G, deriv φ t ≠ 0) :
    ContDiff ℝ ∞ fun t => G t * ((deriv φ t : ℝ) : ℂ)⁻¹ := by
  have h1 : ContDiff ℝ ∞ fun t => ((deriv φ t : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty_iff_deriv.1 hφ).2
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  by_cases ht : t ∈ tsupport G
  · exact hG.contDiffAt.mul (h1.contDiffAt.inv (Complex.ofReal_ne_zero.2 (h0 t ht)))
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 ht] with s hs
    rw [hs, Pi.zero_apply, zero_mul]

theorem exists_bound_oscillating {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (N : ℕ) :
    ∀ G : ℝ → ℂ, ContDiff ℝ ∞ G → HasCompactSupport G → (∀ t ∈ tsupport G, deriv φ t ≠ 0) →
      ∃ C, ∀ x : ℝ, 0 < x → ‖∫ t, G t * Complex.exp (Complex.I * x * φ t)‖ ≤ C / x ^ N := by
  induction N with
  | zero =>
    intro G _ _ _
    refine ⟨∫ t, ‖G t‖, fun x _ => ?_⟩
    rw [pow_zero, div_one]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change ‖G t * Complex.exp (Complex.I * x * φ t)‖ = ‖G t‖
    rw [norm_mul, norm_cexp_phase, mul_one]
  | succ N ih =>
    intro G hG hGc h0
    set q : ℝ → ℂ := fun t => G t * ((deriv φ t : ℝ) : ℂ)⁻¹ with hq
    have hqs : ContDiff ℝ ∞ q := contDiff_div_deriv hφ hG h0
    have hqc : HasCompactSupport q := hGc.mul_right
    obtain ⟨hqd, hqs'⟩ := contDiff_infty_iff_deriv.1 hqs
    have hqc' : HasCompactSupport (deriv q) := hqc.deriv
    have hsub : tsupport (deriv q) ⊆ tsupport G :=
      tsupport_deriv_subset.trans (closure_mono fun t ht => left_ne_zero_of_mul ht)
    obtain ⟨C, hC⟩ := ih (deriv q) hqs' hqc' fun t ht => h0 t (hsub ht)
    refine ⟨C, fun x hx => ?_⟩
    have he : Continuous fun t => Complex.exp (Complex.I * x * φ t) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hφ.continuous))
    have j0 : Integrable fun t => q t * Complex.exp (Complex.I * x * φ t) :=
      (hqs.continuous.mul he).integrable_of_hasCompactSupport hqc.mul_right
    have j1 : Integrable fun t => deriv q t * Complex.exp (Complex.I * x * φ t) :=
      (hqs'.continuous.mul he).integrable_of_hasCompactSupport hqc'.mul_right
    have j2 : Integrable fun t => Complex.I * x * (G t * Complex.exp (Complex.I * x * φ t)) :=
      ((hG.continuous.mul he).integrable_of_hasCompactSupport hGc.mul_right).const_mul _
    have hd (t : ℝ) : HasDerivAt (fun t => q t * Complex.exp (Complex.I * x * φ t))
        (deriv q t * Complex.exp (Complex.I * x * φ t) +
          Complex.I * x * (G t * Complex.exp (Complex.I * x * φ t))) t := by
      have h2 := hasDerivAt_cexp_phase
        ((contDiff_infty_iff_deriv.1 hφ).1 t).hasDerivAt x
      refine ((hqd t).hasDerivAt.fun_mul h2).congr_deriv ?_
      have h3 : q t * ((deriv φ t : ℝ) : ℂ) = G t := by
        by_cases ht : t ∈ tsupport G
        · exact inv_mul_cancel_right₀ (Complex.ofReal_ne_zero.2 (h0 t ht)) _
        · change G t * ((deriv φ t : ℝ) : ℂ)⁻¹ * ((deriv φ t : ℝ) : ℂ) = G t
          rw [image_eq_zero_of_notMem_tsupport ht, zero_mul, zero_mul]
      linear_combination Complex.I * x * Complex.exp (Complex.I * x * φ t) * h3
    have h4 := integral_eq_zero_of_hasDerivAt_of_integrable hd (j1.add j2) j0
    rw [integral_add j1 j2, MeasureTheory.integral_const_mul] at h4
    have h5 : x * ‖∫ t, G t * Complex.exp (Complex.I * x * φ t)‖ =
        ‖∫ t, deriv q t * Complex.exp (Complex.I * x * φ t)‖ := by
      rw [eq_neg_of_add_eq_zero_left h4, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hx.le]
    have h6 := hC x hx
    rw [← h5] at h6
    rw [pow_succ, ← div_div, le_div_iff₀ hx, mul_comm]
    exact h6

/-- *No stationary point.* Let `φ` be real and smooth on `ℝ`, let `g` be smooth with compact
support, and let `φ' ≠ 0` on the support of `g`. Then the integral of `g e^{ixφ}` is `O(x^{-N})` as
`x → ∞` for each `N`.

Partial: This is part 2 of the proposition. Part 1 is `sdpt_endpoints`. -/
@[book "prop:sdpt-endpoints"]
theorem sdpt_endpoints_isBigO {φ : ℝ → ℝ} {g : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (h0 : ∀ t ∈ tsupport g, deriv φ t ≠ 0) (N : ℕ) :
    (fun x : ℝ => ∫ t, g t * Complex.exp (Complex.I * x * φ t)) =O[atTop]
      fun x : ℝ => (x ^ N)⁻¹ := by
  obtain ⟨C, hC⟩ := exists_bound_oscillating hφ N g hg hc h0
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hx.le N)), ← div_eq_mul_inv]
  exact hC x hx

end Math3.N23
