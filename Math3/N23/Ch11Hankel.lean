/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch05Watson
import Math3.N23.Ch07Continuation
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Math3.Core

/-!
# The Hankel transform

The definition of the Hankel transform and Lipschitz's integral for `J_0`.

The proof of Lipschitz's integral differs from the handbook. For `a > |b|` we integrate the power
series of `J_0` term by term and use the binomial series. The general case follows by analytic
continuation in `a`. The bound `|J_0| ≤ 1` on the real line comes from Bessel's integral, which we
prove for the order 0 only.
-/

open Complex Filter MeasureTheory Set
open scoped Nat Real Topology

namespace Math3.N23

/-! ## The definition -/

/-- **Hankel transform.** Let `ν > -1` be real, and let `f` be a continuous function on `(0, ∞)`
with compact support in `(0, ∞)` and complex values. The Hankel transform of order `ν` of `f` is
`H_ν f(y) = ∫_0^∞ f(x) J_ν(xy) x dx` for `y > 0`.

The integral is a Bochner integral, so the definition makes sense for all `ν`, `f` and `y`. For
the functions of the definition it converges absolutely, see `integrableOn_hankel`. -/
@[book "def:melh-hankel"]
noncomputable def hankelTransform (ν : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), f x * besselJ ν ((x * y : ℝ) : ℂ) * x

/-- The integral in the definition of the Hankel transform converges absolutely if `f` is
continuous on `(0, ∞)` with compact support in `(0, ∞)`. -/
@[book "def:melh-hankel"]
theorem integrableOn_hankel (ν : ℝ) {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x : ℝ => f x * besselJ ν ((x * y : ℝ) : ℂ) * x) (Ioi 0) := by
  have h1 : ContinuousOn (fun x : ℝ => besselJ ν ((x * y : ℝ) : ℂ)) (Ioi 0) := by
    refine (analyticOnNhd_besselJ (ν : ℂ)).continuousOn.comp
      (f := fun x : ℝ => ((x * y : ℝ) : ℂ)) (by fun_prop) fun x hx => ?_
    exact Or.inl (by simpa using mul_pos hx hy)
  have h2 : ContinuousOn (fun x : ℝ => f x * besselJ ν ((x * y : ℝ) : ℂ) * x) (Ioi 0) :=
    (hf.mul h1).mul (by fun_prop : Continuous fun x : ℝ => (x : ℂ)).continuousOn
  have h3 : IsCompact (tsupport f) := hc
  refine IntegrableOn.of_forall_sdiff_eq_zero ((h2.mono hs).integrableOn_compact h3)
    measurableSet_Ioi fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport hx.2, zero_mul, zero_mul]

/-! ## The function `J_0` -/

/-- The power series of `J_0`. -/
theorem hasSum_besselJ_zero (z : ℂ) :
    HasSum (fun m : ℕ => (-1) ^ m * (z / 2) ^ (2 * m) / (m ! : ℂ) ^ 2) (besselJ 0 z) := by
  have h1 : (fun m : ℕ => (-1) ^ m * (z / 2) ^ (2 * m) / (m ! : ℂ) ^ 2) =
      fun m : ℕ => (-(z / 2) ^ 2) ^ m * regularizedHGFunCoeff 0 {(0 : ℂ) + 1} m := by
    ext m
    have h2 : Gamma ((0 : ℂ) + 1 + m) = m ! := by
      rw [zero_add, add_comm, Gamma_nat_eq_factorial]
    simp only [regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
      Multiset.map_singleton, Multiset.prod_singleton, h2]
    rw [neg_pow ((z / 2) ^ 2) m, ← pow_mul]
    ring
  have h3 : besselJ 0 z =
      ∑' m : ℕ, (-1) ^ m * (z / 2) ^ (2 * m) / (m ! : ℂ) ^ 2 := by
    rw [h1, besselJ, cpow_zero, one_mul, regularizedHGFun, FormalMultilinearSeries.sum]
    exact tsum_congr fun n => by simp
  rw [h3]
  refine Summable.hasSum ?_
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (‖z / 2‖ ^ 2)) fun m => ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow,
    Complex.norm_natCast, ← pow_mul]
  have h4 : (1 : ℝ) ≤ m ! := Nat.one_le_cast.2 m.factorial_pos
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

theorem prod_mul_factorial (m : ℕ) :
    (∏ i ∈ Finset.range m, (2 * (i : ℝ) + 1) / (2 * i + 2)) * (4 ^ m * (m ! : ℝ) ^ 2) =
      (2 * m)! := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ((2 * (m + 1))! : ℝ) = (2 * m + 2) * ((2 * m + 1) * (2 * m)!) := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [h1, ← ih, Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem ascPochhammer_half_mul_factorial (m : ℕ) :
    (ascPochhammer ℂ m).eval (1 / 2) * (4 ^ m * (m ! : ℂ)) = ((2 * m)! : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ((2 * (m + 1))! : ℂ) = (2 * m + 2) * ((2 * m + 1) * (2 * m)!) := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [h1, ← ih, ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    ring

/-- Bessel's integral for the order 0: `J_0(x) = (1/π) ∫_0^π cos(x sin θ) dθ` for real `x`. -/
theorem besselJ_zero_eq_integral (x : ℝ) :
    besselJ 0 x = ((π⁻¹ * ∫ θ in (0 : ℝ)..π, Real.cos (x * Real.sin θ) : ℝ) : ℂ) := by
  have h1 : HasSum (fun m : ℕ => ∫ θ in (0 : ℝ)..π,
      (-1) ^ m * (x * Real.sin θ) ^ (2 * m) / ((2 * m)! : ℝ))
      (∫ θ in (0 : ℝ)..π, Real.cos (x * Real.sin θ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ => |x| ^ (2 * m) / ((2 * m)! : ℝ)) (fun m => ?_) (fun m => ?_) ?_ ?_ ?_
    · exact (by fun_prop : Continuous fun θ : ℝ =>
        (-1) ^ m * (x * Real.sin θ) ^ (2 * m) / ((2 * m)! : ℝ)).aestronglyMeasurable
    · refine Eventually.of_forall fun θ _ => ?_
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
        Nat.abs_cast]
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (Nat.cast_nonneg _)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one θ)
    · refine Eventually.of_forall fun θ _ => ?_
      exact (Real.summable_pow_div_factorial |x|).comp_injective
        (i := fun m : ℕ => 2 * m) fun a b hab => by
          have : 2 * a = 2 * b := hab
          lia
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun θ _ => Real.hasSum_cos (x * Real.sin θ)
  have h2 := (h1.mul_left π⁻¹)
  have h3 : HasSum (fun m : ℕ => (((-1) ^ m * (x / 2) ^ (2 * m) / (m ! : ℝ) ^ 2 : ℝ) : ℂ))
      (besselJ 0 x) := by
    refine (hasSum_besselJ_zero x).congr_fun fun m => ?_
    push_cast
    rfl
  refine h3.unique (Complex.hasSum_ofReal.2 (h2.congr_fun fun m => ?_))
  have h4 : ∫ θ in (0 : ℝ)..π, (-1) ^ m * (x * Real.sin θ) ^ (2 * m) / ((2 * m)! : ℝ) =
      (-1) ^ m * x ^ (2 * m) / ((2 * m)! : ℝ) * ∫ θ in (0 : ℝ)..π, Real.sin θ ^ (2 * m) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    ring
  rw [h4, integral_sin_pow_even, ← prod_mul_factorial m]
  have h5 : 0 < ∏ i ∈ Finset.range m, (2 * (i : ℝ) + 1) / (2 * i + 2) :=
    Finset.prod_pos fun i _ => by positivity
  have h6 : (x / 2) ^ (2 * m) * 4 ^ m = x ^ (2 * m) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    congr 1
    ring
  have h7 : (0 : ℝ) < m ! := Nat.cast_pos.2 m.factorial_pos
  have h8 := Real.pi_pos
  rw [← h6]
  field_simp

/-- `|J_0(x)| ≤ 1` for real `x`. -/
theorem norm_besselJ_zero_le (x : ℝ) : ‖besselJ 0 x‖ ≤ 1 := by
  rw [besselJ_zero_eq_integral, Complex.norm_real, norm_mul, norm_inv, Real.norm_eq_abs π,
    abs_of_pos Real.pi_pos]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π) (C := 1)
    (f := fun θ => Real.cos (x * Real.sin θ)) fun θ _ => Real.abs_cos_le_one _
  rw [sub_zero, abs_of_pos Real.pi_pos, one_mul] at h1
  rw [inv_mul_le_iff₀ Real.pi_pos, mul_one]
  exact h1

theorem continuous_besselJ_zero_mul (b : ℝ) : Continuous fun x : ℝ => besselJ 0 (b * x) := by
  have h1 : Continuous fun z : ℂ => besselJ 0 z := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    have h2 := (analyticAt_besselJ_int 0 z).continuousAt
    rwa [Int.cast_zero] at h2
  exact h1.comp (by fun_prop : Continuous fun x : ℝ => (b : ℂ) * x)

/-! ## Lipschitz's integral -/

theorem integral_exp_neg_mul_pow {r : ℝ} (hr : 0 < r) (n : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(r * t)) * t ^ n) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-(r * t)) * t ^ n = n ! / r ^ (n + 1) := by
  have h1 : (fun t : ℝ => Real.exp (-(r * t)) * t ^ n) =
      fun t : ℝ => t ^ ((n : ℝ) + 1 - 1) * Real.exp (-(r * t)) := by
    ext t
    rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  rw [h1]
  refine ⟨integrableOn_rpow_mul_exp (by positivity) hr, ?_⟩
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hr, Real.Gamma_nat_eq_factorial]
  have h2 : (1 / r) ^ ((n : ℝ) + 1) = (1 / r) ^ (n + 1) := by exact_mod_cast Real.rpow_natCast _ _
  rw [h2, one_div, inv_pow]
  ring

theorem one_div_mul_rpow {r : ℝ} (hr : 0 < r) (b : ℝ) :
    1 / r * (1 + (b / r) ^ 2) ^ (-(1 / 2) : ℝ) = 1 / (r ^ 2 + b ^ 2) ^ (1 / 2 : ℝ) := by
  have h1 : r ^ 2 + b ^ 2 = r ^ 2 * (1 + (b / r) ^ 2) := by field_simp
  rw [h1, Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow (r ^ 2), Real.sqrt_sq hr.le, one_div, one_div (_ * _), mul_inv]

/-- Lipschitz's integral for real `r > |b|`, from the power series of `J_0`. -/
theorem lipschitz_of_abs_lt {r b : ℝ} (hb : |b| < r) :
    ∫ x in Ioi (0 : ℝ), cexp (-((r : ℂ) * x)) * besselJ 0 (b * x) =
      1 / ((r : ℂ) ^ 2 + (b : ℂ) ^ 2) ^ (1 / 2 : ℂ) := by
  have hr : 0 < r := (abs_nonneg b).trans_lt hb
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set k : ℕ → ℝ := fun m => (-1) ^ m * (b / 2) ^ (2 * m) / (m ! : ℝ) ^ 2 with hk
  set F : ℕ → ℝ → ℂ := fun m x =>
    ((k m * (Real.exp (-(r * x)) * x ^ (2 * m)) : ℝ) : ℂ) with hF
  -- the binomial series
  have hq : ‖(-((b / r : ℝ) : ℂ) ^ 2)‖ < 1 := by
    rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hr]
    exact pow_lt_one₀ (by positivity) ((div_lt_one hr).2 hb) two_ne_zero
  have hbin := (hasSum_one_sub_cpow_neg (1 / 2) hq).mul_left (1 / (r : ℂ))
  have hterm : ∀ m : ℕ, ((k m * (((2 * m)! : ℝ) / r ^ (2 * m + 1)) : ℝ) : ℂ) =
      1 / (r : ℂ) * ((ascPochhammer ℂ m).eval (1 / 2) / (m ! : ℂ) *
        (-((b / r : ℝ) : ℂ) ^ 2) ^ m) := by
    intro m
    have h1 : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have h2 : (4 : ℂ) ^ m * ((b : ℂ) / 2) ^ (2 * m) = (b : ℂ) ^ (2 * m) := by
      rw [pow_mul, pow_mul, ← mul_pow]
      congr 1
      ring
    have h3 : (-((b / r : ℝ) : ℂ) ^ 2) ^ m = (-1) ^ m * (b : ℂ) ^ (2 * m) / (r : ℂ) ^ (2 * m) := by
      rw [neg_pow, ← pow_mul]
      push_cast
      rw [div_pow]
      ring
    rw [h3, ← h2, hk]
    push_cast
    rw [← ascPochhammer_half_mul_factorial m, pow_succ (r : ℂ)]
    field_simp
  have hint : ∀ m, Integrable (F m) (volume.restrict (Ioi 0)) := fun m =>
    ((integral_exp_neg_mul_pow hr (2 * m)).1.const_mul (k m)).ofReal
  have hI : ∀ m, ∫ x in Ioi (0 : ℝ), F m x =
      ((k m * (((2 * m)! : ℝ) / r ^ (2 * m + 1)) : ℝ) : ℂ) := by
    intro m
    rw [hF, integral_complex_ofReal, integral_const_mul, (integral_exp_neg_mul_pow hr (2 * m)).2]
  have hN : ∀ m, ∫ x in Ioi (0 : ℝ), ‖F m x‖ =
      ‖((k m * (((2 * m)! : ℝ) / r ^ (2 * m + 1)) : ℝ) : ℂ)‖ := by
    intro m
    have h1 : ∀ x : ℝ, ‖F m x‖ = |k m| * (Real.exp (-(r * x)) * x ^ (2 * m)) := by
      intro x
      have h2 : 0 ≤ x ^ (2 * m) := by
        rw [pow_mul]
        positivity
      rw [hF, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h2)]
    simp only [h1]
    rw [integral_const_mul, (integral_exp_neg_mul_pow hr (2 * m)).2, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (a := ((2 * m)! : ℝ) / r ^ (2 * m + 1))
        (by positivity)]
  have hsum := hasSum_integral_of_summable_integral_norm hint (by
    simp only [hN, hterm]
    exact hbin.summable.norm)
  simp only [hI, hterm] at hsum
  have h1 := hsum.unique hbin
  have h2 : ∀ x : ℝ, ∑' m, F m x = cexp (-((r : ℂ) * x)) * besselJ 0 (b * x) := by
    intro x
    rw [← ((hasSum_besselJ_zero (b * x)).mul_left (cexp (-((r : ℂ) * x)))).tsum_eq]
    refine tsum_congr fun m => ?_
    rw [hF, hk]
    push_cast
    have h3 : ((b : ℂ) * x / 2) ^ (2 * m) = ((b : ℂ) / 2) ^ (2 * m) * (x : ℂ) ^ (2 * m) := by
      rw [← mul_pow]
      congr 1
      ring
    rw [h3]
    ring
  simp only [h2] at h1
  rw [h1]
  have h3 := congrArg (fun u : ℝ => (u : ℂ)) (one_div_mul_rpow hr b)
  simp only [ofReal_mul, ofReal_div, ofReal_one] at h3
  rw [ofReal_cpow (by positivity), ofReal_cpow (by positivity)] at h3
  push_cast at h3 ⊢
  rw [← h3, sub_neg_eq_add]

/-- `a² + b²` is not a negative number and not 0 if `Re a > 0` and `b` is real. -/
theorem sq_add_sq_mem_slitPlane {a : ℂ} (ha : 0 < a.re) (b : ℝ) :
    a ^ 2 + (b : ℂ) ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases him : a.im = 0
  · left
    have h1 : (a ^ 2 + (b : ℂ) ^ 2).re = a.re ^ 2 + b ^ 2 := by
      simp [pow_two, him]
    rw [h1]
    positivity
  · right
    have h1 : (a ^ 2 + (b : ℂ) ^ 2).im = 2 * (a.re * a.im) := by
      simp [pow_two]
      ring
    rw [h1]
    exact mul_ne_zero two_ne_zero (mul_ne_zero ha.ne' him)

theorem norm_lipschitz_le (a : ℂ) (b : ℝ) (x : ℝ) :
    ‖cexp (-(a * x)) * besselJ 0 (b * x)‖ ≤ Real.exp (-(a.re * x)) := by
  have h1 := norm_besselJ_zero_le (b * x)
  push_cast at h1
  rw [norm_mul, norm_cexp_neg_mul]
  exact mul_le_of_le_one_right (Real.exp_pos _).le h1

theorem aestronglyMeasurable_lipschitz (a : ℂ) (b : ℝ) :
    AEStronglyMeasurable (fun x : ℝ => cexp (-(a * x)) * besselJ 0 (b * x))
      (volume.restrict (Ioi 0)) :=
  ((by fun_prop : Continuous fun x : ℝ => cexp (-(a * x))).mul
    (continuous_besselJ_zero_mul b)).aestronglyMeasurable

/-- **Lipschitz's integral.** Let `Re a > 0` and let `b` be real. With the principal root,
`∫_0^∞ e^{-ax} J_0(bx) dx = 1/√(a² + b²)`, and the integral converges absolutely. -/
@[book "prop:melh-lipschitz"]
theorem melh_lipschitz {a : ℂ} (ha : 0 < a.re) (b : ℝ) :
    IntegrableOn (fun x : ℝ => cexp (-(a * x)) * besselJ 0 (b * x)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), cexp (-(a * x)) * besselJ 0 (b * x) =
        1 / (a ^ 2 + (b : ℂ) ^ 2) ^ (1 / 2 : ℂ) := by
  have hexp : ∀ c : ℝ, 0 < c → IntegrableOn (fun x : ℝ => Real.exp (-(c * x))) (Ioi 0) := by
    intro c hc
    simpa using (integral_exp_neg_mul_pow hc 0).1
  refine ⟨Integrable.mono' (hexp a.re ha) (aestronglyMeasurable_lipschitz a b)
    (Eventually.of_forall (norm_lipschitz_le a b)), ?_⟩
  have hD : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine eqOn_of_eventually_ofReal (D := {z : ℂ | 0 < z.re}) (x := |b| + 1) hD
    (convex_halfSpace_re_gt 0).isPreconnected
    (f := fun a => ∫ x in Ioi (0 : ℝ), cexp (-(a * x)) * besselJ 0 (b * x))
    (g := fun a => 1 / (a ^ 2 + (b : ℂ) ^ 2) ^ (1 / 2 : ℂ)) ?_ ?_ ?_ ?_ ha
  · refine (gmfn_parameter hD (f := fun x a => cexp (-(a * x)) * besselJ 0 (b * x))
      (fun a _ => aestronglyMeasurable_lipschitz a b) (fun x _ => ?_) ?_).1
    · exact Differentiable.differentiableOn (by fun_prop)
    · intro K hKD hK
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨fun _ => 0, integrableOn_zero, fun t _ s hs => (Set.notMem_empty s hs).elim⟩
      obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
      refine ⟨_, hexp w.re (hKD hw), fun x hx s hs => ?_⟩
      refine (norm_lipschitz_le s b x).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
      exact mul_le_mul_of_nonneg_right (hmin hs) (le_of_lt hx)
  · intro z hz
    have hz0 : 0 < z.re := hz
    have h1 := sq_add_sq_mem_slitPlane hz0 b
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (z ^ 2 + (b : ℂ) ^ 2) ^ (1 / 2 : ℂ)) z :=
      DifferentiableAt.cpow (by fun_prop) (differentiableAt_const _) h1
    refine ((differentiableAt_const (1 : ℂ)).div h2 ?_).differentiableWithinAt
    rw [Ne, cpow_eq_zero_iff]
    exact fun h3 => slitPlane_ne_zero h1 h3.1
  · have h1 := abs_nonneg b
    change 0 < ((|b| + 1 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    linarith
  · filter_upwards [lt_mem_nhds (lt_add_one |b|)] with r hr
    exact lipschitz_of_abs_lt hr

end Math3.N23
