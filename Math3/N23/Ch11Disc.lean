/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Math3.N23.Ch09Zeros
import Math3.N23.Ch11Hankel
import Math3.Core

/-!
# N23 Chapter 11: The integral for a disc

The integral of `(sin x / x) J_0(rx)` over the positive axis. For `r = 0` it is the integral of
Dirichlet, which is proved here from `1 / x = ∫_0^∞ e^{-xy} dy`. For `r > 0` a decreasing energy
gives the bound `x J_0(x)² ≤ C` for `x ≥ 1`, so the integral converges absolutely. Its value is the
limit of the integrals with a factor `e^{-ax}`, which are integrals of Lipschitz's formula over the
parameter.
-/

namespace Math3.N23

open Filter MeasureTheory Set Topology

open scoped Real

/-! ## Dirichlet's integral -/

theorem integral_exp_neg_mul_sin (y T : ℝ) :
    ∫ x in (0 : ℝ)..T, Real.exp (-(y * x)) * Real.sin x =
      (1 - Real.exp (-(y * T)) * (Real.cos T + y * Real.sin T)) * (1 + y ^ 2)⁻¹ := by
  have h0 : 1 + y ^ 2 ≠ 0 := by positivity
  have h (x : ℝ) : HasDerivAt
      (fun x : ℝ => -(Real.exp (-(y * x)) * (Real.cos x + y * Real.sin x)) * (1 + y ^ 2)⁻¹)
      (Real.exp (-(y * x)) * Real.sin x) x := by
    have h1 := ((hasDerivAt_id' x).const_mul y).fun_neg.exp
    have h2 := (Real.hasDerivAt_cos x).fun_add ((Real.hasDerivAt_sin x).const_mul y)
    refine ((h1.fun_mul h2).fun_neg.mul_const _).congr_deriv ?_
    field_simp
    ring
  have hc : Continuous fun x : ℝ => Real.exp (-(y * x)) * Real.sin x := by fun_prop
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (hc.intervalIntegrable _ _)).trans ?_
  simp only [mul_zero, neg_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero]
  ring

theorem integral_exp_neg_mul_right {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun y : ℝ => Real.exp (-(y * x))) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), Real.exp (-(y * x)) = 1 / x := by
  have h := integral_exp_neg_mul_pow hx 0
  simp only [pow_zero, mul_one, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one] at h
  simpa only [mul_comm x] using h

theorem integral_sinc_eq {T : ℝ} (hT : 0 < T) :
    ∫ x in (0 : ℝ)..T, Real.sinc x = ∫ y in Ioi (0 : ℝ),
      (1 - Real.exp (-(y * T)) * (Real.cos T + y * Real.sin T)) * (1 + y ^ 2)⁻¹ := by
  set f : ℝ → ℝ → ℝ := fun x y => Real.exp (-(y * x)) * Real.sin x with hf
  have hc : Continuous (Function.uncurry f) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-(p.2 * p.1)) * Real.sin p.1)
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
      exact (integral_exp_neg_mul_right hx.1).1.mul_const (Real.sin x)
    · have h1 : IntegrableOn (fun x : ℝ => |Real.sinc x|) (Ioc 0 T) :=
        (Real.continuous_sinc.abs.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioc
      have h2 : ∀ y : ℝ, ‖Function.uncurry f (x, y)‖ = Real.exp (-(y * x)) * |Real.sin x| :=
        fun y => by
          simp only [Function.uncurry, hf]
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
      simp only [h2]
      rw [integral_mul_const, (integral_exp_neg_mul_right hx.1).2, Real.sinc_of_ne_zero hx.1.ne',
        abs_div, abs_of_pos hx.1]
      ring
  have h1 : ∫ x in (0 : ℝ)..T, Real.sinc x = ∫ x in Ioc 0 T, ∫ y in Ioi (0 : ℝ), f x y := by
    rw [intervalIntegral.integral_of_le hT.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simp only [hf]
    rw [integral_mul_const, (integral_exp_neg_mul_right hx.1).2, Real.sinc_of_ne_zero hx.1.ne']
    ring
  rw [h1, integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [hf]
  rw [← intervalIntegral.integral_of_le hT.le, integral_exp_neg_mul_sin]

/-- Dirichlet's integral: `∫_0^T (sin x / x) dx → π/2` as `T → ∞`. -/
theorem tendsto_integral_sinc :
    Tendsto (fun T : ℝ => ∫ x in (0 : ℝ)..T, Real.sinc x) atTop (𝓝 (π / 2)) := by
  have hb (T : ℝ) (hT : 0 < T) : ‖(∫ x in (0 : ℝ)..T, Real.sinc x) - π / 2‖ ≤ 2 * (1 / T) := by
    obtain ⟨hi, hv⟩ := integral_exp_neg_mul_right hT
    set R : ℝ → ℝ := fun y =>
      Real.exp (-(y * T)) * (Real.cos T + y * Real.sin T) * (1 + y ^ 2)⁻¹ with hR
    have hRc : Continuous R := by
      have h1 : Continuous fun y : ℝ => (1 + y ^ 2)⁻¹ :=
        (by fun_prop : Continuous fun y : ℝ => 1 + y ^ 2).inv₀ fun y => by positivity
      exact (by fun_prop : Continuous fun y : ℝ =>
        Real.exp (-(y * T)) * (Real.cos T + y * Real.sin T)).mul h1
    have hRb (y : ℝ) : ‖R y‖ ≤ 2 * Real.exp (-(y * T)) := by
      have h1 : |Real.cos T + y * Real.sin T| ≤ 1 + |y| := by
        refine (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one T) ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg y) (Real.abs_sin_le_one T)
      have h2 : 0 < 1 + y ^ 2 := by positivity
      have h3 : 1 + |y| ≤ 2 * (1 + y ^ 2) := by nlinarith [sq_nonneg (|y| - 1), sq_abs y]
      have h4 : |Real.cos T + y * Real.sin T| * (1 + y ^ 2)⁻¹ ≤ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ h2]
        exact h1.trans h3
      rw [hR, Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp, abs_of_pos (inv_pos.2 h2),
        mul_assoc, mul_comm 2]
      exact mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    have hRi : IntegrableOn R (Ioi 0) :=
      Integrable.mono' (hi.const_mul 2) hRc.aestronglyMeasurable (Eventually.of_forall hRb)
    have h1 : ∫ x in (0 : ℝ)..T, Real.sinc x = π / 2 - ∫ y in Ioi (0 : ℝ), R y := by
      have h2 : ∫ y in Ioi (0 : ℝ), (1 + y ^ 2)⁻¹ = π / 2 := by
        rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
      rw [integral_sinc_eq hT, ← h2, ← integral_sub integrable_inv_one_add_sq.integrableOn hRi]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hR]
      ring
    have h3 := norm_integral_le_of_norm_le (hi.const_mul 2) (Eventually.of_forall hRb)
    rw [integral_const_mul, hv] at h3
    rwa [h1, sub_sub_cancel_left, norm_neg]
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h0 : Tendsto (fun T : ℝ => 2 * (1 / T)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℝ))).div_atTop tendsto_id
    have h' := h.const_mul (2 : ℝ)
    rwa [mul_zero] at h'
  refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ h0
  filter_upwards [eventually_gt_atTop 0] with T hT using hb T hT

/-! ## The bound of `J_0` -/

theorem besselJ_zero_ofReal (x : ℝ) : Complex.besselJ 0 x = (besselReal 0 x : ℂ) := by
  rw [ofReal_besselReal, besselJ_eq_core, Complex.cpow_zero, one_mul, Complex.ofReal_zero]

theorem abs_besselReal_zero_le (x : ℝ) : |besselReal 0 x| ≤ 1 := by
  have h := norm_besselJ_zero_le x
  rwa [besselJ_zero_ofReal, Complex.norm_real] at h

theorem besselReal_zero_zero : besselReal 0 0 = 1 := by
  have h := besselJ_zero_eq_integral 0
  rw [besselJ_zero_ofReal, Complex.ofReal_inj] at h
  rw [h]
  simp [Real.pi_ne_zero]

/-- The energy of the normal form of Bessel's equation of order 0. -/
private noncomputable def discE (x : ℝ) : ℝ :=
  x * x * x * (besselReal (0 + 1) x * besselReal (0 + 1) x) / 4 -
    x * (besselReal (0 + 1) x * besselReal 0 x) / 2 +
    besselReal 0 x * besselReal 0 x / (2 * x) + x * (besselReal 0 x * besselReal 0 x)

private theorem hasDerivAt_discE {x : ℝ} (hx : 0 < x) :
    HasDerivAt discE (-(besselReal 0 x * besselReal 0 x / (2 * (x * x)))) x := by
  have hj := hasDerivAt_besselReal 0 x
  have hk := hasDerivAt_besselReal (0 + 1) x
  have hi := hasDerivAt_id' x
  have hL : besselReal (0 + 1 + 1) x =
      4 * (besselReal (0 + 1) x - besselReal 0 x) / (x * x) := by
    have h := besselReal_rec 0 x
    rw [eq_div_iff (mul_pos hx hx).ne']
    linear_combination 4 * h
  rw [hL] at hk
  refine (((((((hi.fun_mul hi).fun_mul hi).fun_mul (hk.fun_mul hk)).div_const 4).fun_sub
    ((hi.fun_mul (hk.fun_mul hj)).div_const 2)).fun_add
    ((hj.fun_mul hj).fun_div (hi.const_mul 2) (mul_pos two_pos hx).ne')).fun_add
    (hi.fun_mul (hj.fun_mul hj))).congr_deriv ?_
  generalize besselReal (0 + 1) x = K
  generalize besselReal 0 x = J
  field_simp
  ring

private theorem mul_sq_le_discE {x : ℝ} (hx : 0 < x) : x * besselReal 0 x ^ 2 ≤ discE x := by
  have h : discE x - x * besselReal 0 x ^ 2 =
      ((x * x * besselReal (0 + 1) x - besselReal 0 x) ^ 2 + besselReal 0 x ^ 2) / (4 * x) := by
    rw [discE]
    field_simp
    ring
  have h1 : 0 ≤ ((x * x * besselReal (0 + 1) x - besselReal 0 x) ^ 2 + besselReal 0 x ^ 2) /
      (4 * x) := by positivity
  linarith

/-- `J_0(x) = O(x^{-1/2})`: the function `x J_0(x)²` is bounded for `x ≥ 1`. -/
theorem exists_mul_besselReal_zero_sq_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → x * besselReal 0 x ^ 2 ≤ C := by
  have hanti : AntitoneOn discE (Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) (fun x hx => ?_) (fun x hx => ?_)
      fun x hx => ?_
    · exact (hasDerivAt_discE (one_pos.trans_le hx)).continuousAt.continuousWithinAt
    · rw [interior_Ici] at hx
      exact (hasDerivAt_discE (one_pos.trans hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      rw [(hasDerivAt_discE (one_pos.trans hx)).deriv]
      exact neg_nonpos.2 (div_nonneg (mul_self_nonneg _)
        (mul_nonneg two_pos.le (mul_self_nonneg x)))
  refine ⟨discE 1, ?_, fun x hx => ?_⟩
  · exact (mul_nonneg one_pos.le (sq_nonneg _)).trans (mul_sq_le_discE one_pos)
  · exact (mul_sq_le_discE (one_pos.trans_le hx)).trans (hanti self_mem_Ici hx hx)

theorem continuous_sinc_mul_besselReal (r : ℝ) :
    Continuous fun x : ℝ => Real.sinc x * besselReal 0 (r * x) :=
  Real.continuous_sinc.mul ((continuous_besselReal 0).comp (continuous_const_mul r))

theorem abs_sinc_le_inv {x : ℝ} (hx : 0 < x) : |Real.sinc x| ≤ x⁻¹ := by
  rw [Real.sinc_of_ne_zero hx.ne', abs_div, abs_of_pos hx, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_pos.2 hx).le (Real.abs_sin_le_one x)

/-- For `r > 0` the function `(sin x / x) J_0(rx)` is integrable on the positive axis. -/
theorem integrableOn_sinc_mul_besselReal {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => Real.sinc x * besselReal 0 (r * x)) (Ioi 0) := by
  obtain ⟨C, hC, hb⟩ := exists_mul_besselReal_zero_sq_le
  have hR : (0 : ℝ) < 1 / r := one_div_pos.2 hr
  have hc := continuous_sinc_mul_besselReal r
  rw [← Ioc_union_Ioi_eq_Ioi hR.le]
  refine IntegrableOn.union (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  have h1 : IntegrableOn (fun x : ℝ => √(C / r) * x ^ (-(3 / 2) : ℝ)) (Ioi (1 / r)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hR).const_mul _
  refine Integrable.mono' h1 hc.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_))
  have hx0 : 0 < x := hR.trans hx
  have hrx : 1 ≤ r * x := by
    have h := (div_lt_iff₀' hr).1 hx
    exact h.le
  have h2 : (x ^ (-(1 / 2) : ℝ)) ^ 2 = x⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_neg_one x]
    norm_num
  have h3 : |besselReal 0 (r * x)| ≤ √(C / r) * x ^ (-(1 / 2) : ℝ) := by
    refine abs_le_of_sq_le_sq ?_
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hx0.le _))
    rw [mul_pow, h2, Real.sq_sqrt (div_nonneg hC hr.le), ← div_eq_mul_inv, div_div,
      le_div_iff₀ (mul_pos hr hx0), mul_comm]
    exact hb _ hrx
  have h4 : x ^ (-(3 / 2) : ℝ) = x⁻¹ * x ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx0]
    norm_num
  rw [Real.norm_eq_abs, abs_mul, h4]
  calc |Real.sinc x| * |besselReal 0 (r * x)|
      ≤ x⁻¹ * (√(C / r) * x ^ (-(1 / 2) : ℝ)) :=
        mul_le_mul (abs_sinc_le_inv hx0) h3 (abs_nonneg _) (inv_pos.2 hx0).le
    _ = √(C / r) * (x⁻¹ * x ^ (-(1 / 2) : ℝ)) := by ring

/-! ## The integral with a factor for damping -/

theorem integral_cexp_mul_I_symm {x : ℝ} (hx : 0 < x) :
    ∫ t in (-1 : ℝ)..1, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) = 2 * (Real.sinc x : ℂ) := by
  have h := intervalIntegral.integral_comp_mul_right (a := -1) (b := 1)
    (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I)) hx.ne'
  rw [neg_one_mul, one_mul, integral_exp_mul_I_eq_sinc] at h
  refine h.trans ?_
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  rw [Complex.real_smul, Complex.ofReal_inv]
  field_simp

theorem integral_damped {a : ℝ} (ha : 0 < a) (r : ℝ) :
    ((∫ x in Ioi (0 : ℝ), 2 * (Real.exp (-(a * x)) * (Real.sinc x * besselReal 0 (r * x))) : ℝ) : ℂ)
      = ∫ t in (-1 : ℝ)..1, 1 / (((a : ℂ) - t * Complex.I) ^ 2 + (r : ℂ) ^ 2) ^ (1 / 2 : ℂ) := by
  set f : ℝ → ℝ → ℂ := fun x t =>
    Complex.exp (-(((a : ℂ) - t * Complex.I) * x)) * Complex.besselJ 0 (r * x) with hf
  have hre (t : ℝ) : ((a : ℂ) - t * Complex.I).re = a := by simp
  have hc : Continuous (Function.uncurry f) := by
    have h1 : Continuous fun p : ℝ × ℝ =>
        Complex.exp (-(((a : ℂ) - p.2 * Complex.I) * p.1)) := by fun_prop
    exact h1.mul ((continuous_besselJ_zero_mul r).comp continuous_fst)
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc (-1) 1))) := by
    have h1 : Integrable (fun x : ℝ => Real.exp (-(a * x))) (volume.restrict (Ioi 0)) := by
      have h := (integral_exp_neg_mul_pow ha 0).1
      simp only [pow_zero, mul_one] at h
      exact h
    refine (h1.comp_fst (volume.restrict (Ioc (-1 : ℝ) 1))).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    have h := norm_lipschitz_le ((a : ℂ) - p.2 * Complex.I) r p.1
    rw [hre] at h
    exact h
  have h1 : ∀ x ∈ Ioi (0 : ℝ),
      ((2 * (Real.exp (-(a * x)) * (Real.sinc x * besselReal 0 (r * x))) : ℝ) : ℂ) =
        ∫ t in Ioc (-1 : ℝ) 1, f x t := by
    intro x hx
    have h2 : ∀ t : ℝ, f x t = ((Real.exp (-(a * x)) * besselReal 0 (r * x) : ℝ) : ℂ) *
        Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) := fun t => by
      have h3 := besselJ_zero_ofReal (r * x)
      push_cast at h3
      simp only [hf]
      rw [h3, show -(((a : ℂ) - t * Complex.I) * x) =
        ((-(a * x) : ℝ) : ℂ) + ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_add,
        ← Complex.ofReal_exp, Complex.ofReal_mul (Real.exp _)]
      ring
    rw [← intervalIntegral.integral_of_le (by norm_num)]
    simp only [h2]
    rw [intervalIntegral.integral_const_mul, integral_cexp_mul_I_symm hx]
    push_cast
    ring
  rw [← integral_complex_ofReal, setIntegral_congr_fun measurableSet_Ioi h1,
    integral_integral_swap hint, intervalIntegral.integral_of_le (by norm_num)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  exact (melh_lipschitz (a := (a : ℂ) - t * Complex.I) (by rwa [hre]) r).2

/-- The real part of `1/√w` for the principal root. -/
theorem re_one_div_cpow_half (w : ℂ) :
    (1 / w ^ (1 / 2 : ℂ)).re = √((‖w‖ + w.re) / 2) / ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [Complex.zero_cpow (by norm_num)]
    simp
  have h1 : w ^ (1 / 2 : ℂ) * w ^ (1 / 2 : ℂ) = w := by
    rw [← Complex.cpow_add _ _ hw]
    norm_num
  have h2 : 0 ≤ (w ^ (1 / 2 : ℂ)).re := by
    rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re]
    have h : (Complex.log w * (1 / 2)).im = w.arg / 2 := by
      rw [show Complex.log w * (1 / 2) = ((1 / 2 : ℝ) : ℂ) * Complex.log w by push_cast; ring,
        Complex.im_ofReal_mul, Complex.log_im]
      ring
    rw [h]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
    · linarith [Complex.neg_pi_lt_arg w]
    · linarith [Complex.arg_le_pi w]
  generalize w ^ (1 / 2 : ℂ) = s at h1 h2
  have h3 : ‖w‖ = Complex.normSq s := by
    rw [← h1, norm_mul, ← sq, Complex.sq_norm]
  have h4 : w.re = s.re ^ 2 - s.im ^ 2 := by
    rw [← h1, Complex.mul_re]
    ring
  have h5 : (‖w‖ + w.re) / 2 = s.re ^ 2 := by
    rw [h3, h4, Complex.normSq_apply]
    ring
  rw [h5, Real.sqrt_sq h2, h3, one_div, Complex.inv_re]

theorem abs_re_one_div_cpow_half_le (w : ℂ) : |(1 / w ^ (1 / 2 : ℂ)).re| ≤ 1 / √‖w‖ := by
  rw [re_one_div_cpow_half, abs_of_nonneg (by positivity), ← Real.sqrt_div_self']
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg w)
  linarith [Complex.re_le_norm w]

/-- The argument of the root in Lipschitz's formula. -/
theorem abs_sq_sub_sq_le_norm (a t r : ℝ) :
    |t ^ 2 - r ^ 2| ≤ ‖((a : ℂ) - t * Complex.I) ^ 2 + (r : ℂ) ^ 2‖ := by
  have h1 : ((a : ℂ) - t * Complex.I) ^ 2 + (r : ℂ) ^ 2 =
      ((a ^ 2 - t ^ 2 + r ^ 2 : ℝ) : ℂ) + ((-(2 * a * t) : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (t : ℂ) ^ 2 * Complex.I_sq
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h1, Complex.sq_norm, Complex.normSq_add_mul_I]
  have h2 : (a ^ 2 - t ^ 2 + r ^ 2) ^ 2 + (-(2 * a * t)) ^ 2 =
      (t ^ 2 - r ^ 2) ^ 2 + (2 * a ^ 2 * (r ^ 2 + t ^ 2) + (a ^ 2) ^ 2) := by ring
  rw [h2]
  exact le_add_of_nonneg_right (by positivity)

/-! ## The integrable bound -/

theorem intervalIntegrable_one_div_sqrt (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => 1 / √x) volume a b := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := a) (b := b) (r := -(1 / 2))
    (by norm_num)
  refine h.mono_fun (Measurable.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun x => ?_)
  change ‖1 / √x‖ ≤ ‖x ^ (-(1 / 2) : ℝ)‖
  rcases le_total 0 x with hx | hx
  · rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow, one_div]
  · rw [Real.sqrt_eq_zero_of_nonpos hx, div_zero, norm_zero]
    exact norm_nonneg _

theorem intervalIntegrable_one_div_sqrt_abs_sub (c : ℝ) :
    IntervalIntegrable (fun t : ℝ => 1 / √|t - c|) volume (-1) 1 := by
  have i1 : IntervalIntegrable (fun t : ℝ => 1 / √(t - c)) volume (-1) 1 := by
    have h := (intervalIntegrable_one_div_sqrt (-1 - c) (1 - c)).comp_sub_right c eNorm_ne_top
    rwa [sub_add_cancel, sub_add_cancel] at h
  have i2 : IntervalIntegrable (fun t : ℝ => 1 / √(c - t)) volume (-1) 1 := by
    have h := (intervalIntegrable_one_div_sqrt (c + 1) (c - 1)).comp_sub_left c eNorm_ne_top
    rwa [sub_add_cancel_left, sub_sub_cancel] at h
  refine (i1.add i2).mono_fun' (Measurable.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun t => ?_)
  have h1 : 0 ≤ 1 / √(t - c) := by positivity
  have h2 : 0 ≤ 1 / √(c - t) := by positivity
  beta_reduce
  rw [Real.norm_of_nonneg (by positivity)]
  rcases le_total c t with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub]
    linarith

theorem one_div_sqrt_mul_le {r A B : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hB : r ≤ B) :
    1 / √(A * B) ≤ 1 / √r * (1 / √A) := by
  rw [Real.sqrt_mul hA, one_div_mul_one_div, mul_comm (√A)]
  rw [← one_div_mul_one_div, ← one_div_mul_one_div]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (Real.sqrt_pos.2 hr)
    (Real.sqrt_le_sqrt hB)) (by positivity)

theorem intervalIntegrable_one_div_sqrt_abs_sq_sub {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (fun t : ℝ => 1 / √|t ^ 2 - r ^ 2|) volume (-1) 1 := by
  refine (((intervalIntegrable_one_div_sqrt_abs_sub r).add
    (intervalIntegrable_one_div_sqrt_abs_sub (-r))).const_mul (1 / √r)).mono_fun'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun t => ?_)
  have h1 : 0 ≤ 1 / √r * (1 / √|t - r|) := by positivity
  have h2 : 0 ≤ 1 / √r * (1 / √|t - -r|) := by positivity
  beta_reduce
  rw [Real.norm_of_nonneg (by positivity), mul_add]
  rcases le_total 0 t with h | h
  · have h3 : |t ^ 2 - r ^ 2| = |t - r| * |t - -r| := by
      rw [← abs_mul]
      congr 1
      ring
    have h4 : r ≤ |t - -r| := by
      refine le_trans ?_ (le_abs_self _)
      linarith
    have h5 := one_div_sqrt_mul_le hr (abs_nonneg (t - r)) h4
    rw [h3]
    linarith
  · have h3 : |t ^ 2 - r ^ 2| = |t - -r| * |t - r| := by
      rw [← abs_mul]
      congr 1
      ring
    have h4 : r ≤ |t - r| := by
      refine le_trans ?_ (neg_le_abs _)
      linarith
    have h5 := one_div_sqrt_mul_le hr (abs_nonneg (t - -r)) h4
    rw [h3]
    linarith

/-- `∫ dt/√(r² - t²)` over the part of `[-1, 1]` with `|t| < r`. For `|t| > r` the integrand is 0,
since the root of a negative number is 0 in Mathlib. -/
theorem integral_one_div_sqrt_sq_sub {r : ℝ} (hr : 0 < r) :
    ∫ t in (-1 : ℝ)..1, 1 / √(r ^ 2 - t ^ 2) = 2 * Real.arcsin (1 / r) := by
  have hi : IntervalIntegrable (fun t : ℝ => 1 / √(r ^ 2 - t ^ 2)) volume (-1) 1 := by
    refine (intervalIntegrable_one_div_sqrt_abs_sq_sub hr).mono_fun'
      (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [Real.norm_of_nonneg (by positivity)]
    rcases le_total (r ^ 2 - t ^ 2) 0 with h | h
    · rw [Real.sqrt_eq_zero_of_nonpos h, div_zero]
      positivity
    · rw [abs_sub_comm, abs_of_nonneg h]
  have h := integral_eq_of_hasDerivAt_off_countable_of_le (fun t : ℝ => Real.arcsin (t / r))
    (fun t : ℝ => 1 / √(r ^ 2 - t ^ 2)) (by norm_num : (-1 : ℝ) ≤ 1)
    ((Set.toFinite {r, -r}).countable)
    (Real.continuous_arcsin.comp (continuous_id.div_const r)).continuousOn (fun t ht => ?_) hi
  · rw [h, neg_div, Real.arcsin_neg]
    ring
  · have ht2 : t ≠ r ∧ t ≠ -r := by simpa [not_or] using ht.2
    have h1 : t / r ≠ -1 := fun h1 => ht2.2 (by rw [div_eq_iff hr.ne'] at h1; linarith)
    have h2 : t / r ≠ 1 := fun h2 => ht2.1 (by rw [div_eq_iff hr.ne'] at h2; linarith)
    refine ((Real.hasDerivAt_arcsin h1 h2).comp t ((hasDerivAt_id' t).div_const r)).congr_deriv ?_
    have h3 : r ^ 2 - t ^ 2 = r ^ 2 * (1 - (t / r) ^ 2) := by field_simp
    rw [h3, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, one_div_mul_one_div, mul_comm]

/-! ## The limit -/

theorem tendsto_re_one_div_cpow_half {t r : ℝ} (h : t ^ 2 - r ^ 2 ≠ 0) :
    Tendsto (fun a : ℝ =>
      (1 / (((a : ℂ) - t * Complex.I) ^ 2 + (r : ℂ) ^ 2) ^ (1 / 2 : ℂ)).re) (𝓝[>] 0)
      (𝓝 (1 / √(r ^ 2 - t ^ 2))) := by
  simp only [re_one_div_cpow_half]
  set w : ℝ → ℂ := fun a => ((a : ℂ) - t * Complex.I) ^ 2 + (r : ℂ) ^ 2 with hw
  have hwc : Continuous w := by fun_prop
  have hw0 : w 0 = ((r ^ 2 - t ^ 2 : ℝ) : ℂ) := by
    simp only [hw]
    push_cast
    linear_combination (t : ℂ) ^ 2 * Complex.I_sq
  have hu : r ^ 2 - t ^ 2 ≠ 0 := fun h1 => h (by linarith)
  have hn : ‖w 0‖ = |r ^ 2 - t ^ 2| := by rw [hw0, Complex.norm_real, Real.norm_eq_abs]
  have hc : ContinuousAt (fun a : ℝ => √((‖w a‖ + (w a).re) / 2) / ‖w a‖) 0 := by
    refine ContinuousAt.div₀ ?_ hwc.norm.continuousAt ?_
    · exact (((hwc.norm.add (Complex.continuous_re.comp hwc)).div_const 2).sqrt).continuousAt
    · change ‖w 0‖ ≠ 0
      rw [hn]
      exact abs_ne_zero.2 hu
  have hval : √((‖w 0‖ + (w 0).re) / 2) / ‖w 0‖ = 1 / √(r ^ 2 - t ^ 2) := by
    rw [hn, hw0, Complex.ofReal_re]
    rcases lt_or_gt_of_ne hu with h1 | h1
    · rw [abs_of_neg h1, neg_add_cancel, zero_div, Real.sqrt_zero, zero_div,
        Real.sqrt_eq_zero_of_nonpos h1.le, div_zero]
    · rw [abs_of_pos h1, add_self_div_two, Real.sqrt_div_self']
  have h2 : Tendsto (fun a : ℝ => √((‖w a‖ + (w a).re) / 2) / ‖w a‖) (𝓝 0)
      (𝓝 (1 / √(r ^ 2 - t ^ 2))) := by
    rw [← hval]
    exact hc
  exact h2.mono_left nhdsWithin_le_nhds

theorem continuous_one_div_cpow_half {a : ℝ} (ha : 0 < a) (r : ℝ) :
    Continuous fun t : ℝ =>
      1 / (((a : ℂ) - t * Complex.I) ^ 2 + (r : ℂ) ^ 2) ^ (1 / 2 : ℂ) := by
  have hs (t : ℝ) : ((a : ℂ) - t * Complex.I) ^ 2 + (r : ℂ) ^ 2 ∈ Complex.slitPlane :=
    sq_add_sq_mem_slitPlane (by simpa using ha) r
  have h1 : Continuous fun t : ℝ => ((a : ℂ) - t * Complex.I) ^ 2 + (r : ℂ) ^ 2 := by fun_prop
  refine Continuous.div₀ continuous_const (h1.cpow continuous_const hs) fun t => ?_
  exact Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.slitPlane_ne_zero (hs t)))

/-- The integral of `(sin x / x) J_0(rx)` over the positive axis for `r > 0`. -/
theorem integral_sinc_mul_besselReal {r : ℝ} (hr : 0 < r) :
    ∫ x in Ioi (0 : ℝ), Real.sinc x * besselReal 0 (r * x) = Real.arcsin (1 / r) := by
  have hi := integrableOn_sinc_mul_besselReal hr
  have hc := continuous_sinc_mul_besselReal r
  have h1 : Tendsto (fun a : ℝ => ∫ x in Ioi (0 : ℝ),
      2 * (Real.exp (-(a * x)) * (Real.sinc x * besselReal 0 (r * x)))) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi (0 : ℝ), 2 * (Real.sinc x * besselReal 0 (r * x)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => 2 * ‖Real.sinc x * besselReal 0 (r * x)‖) ?_ ?_ (hi.norm.const_mul 2) ?_
    · refine Eventually.of_forall fun a => Continuous.aestronglyMeasurable ?_
      exact ((by fun_prop : Continuous fun x : ℝ => Real.exp (-(a * x))).mul hc).const_mul 2
    · filter_upwards [self_mem_nhdsWithin] with a ha
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
      have h2 : Real.exp (-(a * x)) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_pos (mem_Ioi.1 ha) (mem_Ioi.1 hx)).le)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg two_pos.le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) h2) two_pos.le
    · refine Eventually.of_forall fun x => ?_
      have h2 : Continuous fun a : ℝ =>
          2 * (Real.exp (-(a * x)) * (Real.sinc x * besselReal 0 (r * x))) := by fun_prop
      have h3 := h2.tendsto 0
      simp only [zero_mul, neg_zero, Real.exp_zero, one_mul] at h3
      exact h3.mono_left nhdsWithin_le_nhds
  have hne : ∀ᵐ t : ℝ, t ^ 2 - r ^ 2 ≠ 0 := by
    filter_upwards [((Set.toFinite {r, -r}).countable).ae_notMem volume] with t ht h2
    refine ht ?_
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 h2) with h3 | h3
    · exact Or.inl h3
    · exact Or.inr h3
  have h2 : Tendsto (fun a : ℝ => ∫ t in (-1 : ℝ)..1,
      (1 / (((a : ℂ) - t * Complex.I) ^ 2 + (r : ℂ) ^ 2) ^ (1 / 2 : ℂ)).re) (𝓝[>] 0)
      (𝓝 (∫ t in (-1 : ℝ)..1, 1 / √(r ^ 2 - t ^ 2))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t => 1 / √|t ^ 2 - r ^ 2|) ?_ ?_ (intervalIntegrable_one_div_sqrt_abs_sq_sub hr) ?_
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact (Complex.continuous_re.comp
        (continuous_one_div_cpow_half (mem_Ioi.1 ha) r)).aestronglyMeasurable
    · refine Eventually.of_forall fun a => ?_
      filter_upwards [hne] with t ht _
      refine (abs_re_one_div_cpow_half_le _).trans ?_
      exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (abs_pos.2 ht))
        (Real.sqrt_le_sqrt (abs_sq_sub_sq_le_norm a t r))
    · filter_upwards [hne] with t ht _
      exact tendsto_re_one_div_cpow_half ht
  have h3 : (fun a : ℝ => ∫ t in (-1 : ℝ)..1,
      (1 / (((a : ℂ) - t * Complex.I) ^ 2 + (r : ℂ) ^ 2) ^ (1 / 2 : ℂ)).re) =ᶠ[𝓝[>] 0]
      fun a : ℝ => ∫ x in Ioi (0 : ℝ),
        2 * (Real.exp (-(a * x)) * (Real.sinc x * besselReal 0 (r * x))) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have h4 := Complex.reCLM.intervalIntegral_comp_comm
      ((continuous_one_div_cpow_half (mem_Ioi.1 ha) r).intervalIntegrable (μ := volume) (-1) 1)
    simp only [Complex.reCLM_apply] at h4
    rw [h4, ← integral_damped (mem_Ioi.1 ha) r, Complex.ofReal_re]
  have h4 := tendsto_nhds_unique (h2.congr' h3) h1
  rw [integral_one_div_sqrt_sq_sub hr, integral_const_mul] at h4
  linarith

/-! ## The theorem -/

/-- *The integral for a disc.* Let `r ≥ 0`. As an improper integral, `∫_0^∞ (sin x / x) J_0(rx) dx`
is `π/2` for `0 ≤ r ≤ 1` and `arcsin (1/r)` for `r > 1`. For `r > 0` the integral converges
absolutely.

The improper integral is the limit of the integrals over `[0, T]` as `T → ∞`. -/
@[book "prop:melh-disc"]
theorem melh_disc {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun T : ℝ =>
          ∫ x in (0 : ℝ)..T, ((Real.sin x / x : ℝ) : ℂ) * Complex.besselJ 0 (r * x))
        atTop (𝓝 ((if r ≤ 1 then π / 2 else Real.arcsin (1 / r) : ℝ) : ℂ)) ∧
      (0 < r → IntegrableOn (fun x : ℝ => ((Real.sin x / x : ℝ) : ℂ) * Complex.besselJ 0 (r * x))
        (Ioi 0)) := by
  have he : ∀ x : ℝ, 0 < x → ((Real.sin x / x : ℝ) : ℂ) * Complex.besselJ 0 (r * x) =
      ((Real.sinc x * besselReal 0 (r * x) : ℝ) : ℂ) := fun x hx => by
    have h := besselJ_zero_ofReal (r * x)
    rw [Complex.ofReal_mul r x] at h
    rw [h, Real.sinc_of_ne_zero hx.ne', Complex.ofReal_mul (Real.sin x / x)]
  have hT : (fun T : ℝ => ((∫ x in (0 : ℝ)..T, Real.sinc x * besselReal 0 (r * x) : ℝ) : ℂ))
      =ᶠ[atTop] fun T : ℝ => ∫ x in (0 : ℝ)..T,
        ((Real.sin x / x : ℝ) : ℂ) * Complex.besselJ 0 (r * x) := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_of_le hT.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx => (he x hx.1).symm
  constructor
  · refine Tendsto.congr' hT ((Complex.continuous_ofReal.tendsto _).comp ?_)
    rcases hr.eq_or_lt with rfl | hr0
    · rw [ite_eq_left zero_le_one]
      refine tendsto_integral_sinc.congr fun T => ?_
      simp only [zero_mul, besselReal_zero_zero, mul_one]
    · have h1 := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_sinc_mul_besselReal hr0)
        tendsto_id
      rw [integral_sinc_mul_besselReal hr0] at h1
      split_ifs with h2
      · rw [Real.arcsin_of_one_le ((one_le_div hr0).2 h2)] at h1
        exact h1
      · exact h1
  · intro hr0
    have h1 : IntegrableOn (fun x : ℝ => ((Real.sinc x * besselReal 0 (r * x) : ℝ) : ℂ)) (Ioi 0) :=
      (integrableOn_sinc_mul_besselReal hr0).ofReal
    exact h1.congr_fun (fun x hx => (he x hx).symm) measurableSet_Ioi

end Math3.N23
