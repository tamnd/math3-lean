/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.ContinuousMap.Weierstrass
import Math3.N23.Ch06Legendre
import Math3.N23.Ch08Measure
import Math3.N23.Ch09Poisson
import Math3.N23.Ch09Second
import Math3.Core

/-!
# N23 Chapter 9: the expansion of a plane wave

The function `e^{ir cos θ}` is a series of the Legendre polynomials with the spherical Bessel
functions as coefficients. The proof finds the integrals of `e^{irt} P_n(t)` by Rodrigues' formula
and by Poisson's integral. Then the sum of the series and `e^{irt}` have the same moments on
`[-1, 1]`, and the theorem of Weierstrass gives that they are equal.
-/

open Filter MeasureTheory Polynomial Set Topology
open scoped Nat Real

namespace Math3.N23

/-! ## Integrals of the Legendre polynomials -/

private theorem ofReal_eval_eq_aeval (P : ℝ[X]) (t : ℝ) :
    ((P.eval t : ℝ) : ℂ) = aeval (t : ℂ) P :=
  (aeval_algebraMap_apply_eq_algebraMap_eval t P).symm

/-- The Legendre polynomials have an absolute value at most `1` on `[-1, 1]`. -/
theorem abs_legendre_le_one {n : ℕ} {P : ℝ[X]} (hP : IsJacobi 0 0 n P) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : |P.eval t| ≤ 1 := by
  have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1 := sdpt_legendre_integral hP (x := (t : ℂ)) (r := ((√(1 - t ^ 2) : ℝ) : ℂ) * Complex.I)
    (by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt h0]
      push_cast
      ring)
  have h2 : ‖∫ θ in (0 : ℝ)..π, ((t : ℂ) + ((√(1 - t ^ 2) : ℝ) : ℂ) * Complex.I *
      ((Real.cos θ : ℝ) : ℂ)) ^ n‖ ≤ 1 * |π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ?_
    have h3 : (t : ℂ) + ((√(1 - t ^ 2) : ℝ) : ℂ) * Complex.I * ((Real.cos θ : ℝ) : ℂ) =
        (t : ℂ) + ((√(1 - t ^ 2) * Real.cos θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h3, Complex.norm_add_mul_I]
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    rw [mul_pow, Real.sq_sqrt h0]
    have h4 := mul_le_mul_of_nonneg_left (Real.cos_sq_le_one θ) h0
    linarith
  rw [sub_zero, one_mul, abs_of_pos Real.pi_pos] at h2
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_eval_eq_aeval, h1, norm_mul, norm_div,
    norm_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, one_div,
    inv_mul_le_iff₀ Real.pi_pos, mul_one]
  exact h2

/-- The weight of the Legendre polynomials is `1`. -/
private theorem legendreWeight_int (h h' : (-1 : ℝ) < 0) (q : ℝ[X]) :
    (jacobiWeight h h').int q = ∫ t in (-1 : ℝ)..1, q.eval t := by
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  simp only [PearsonWeight.int, jacobiWeight, Real.rpow_zero, one_mul]

/-- The moments of the Legendre polynomials. -/
theorem integral_pow_mul_legendre {n : ℕ} {P : ℝ[X]} (hP : IsJacobi 0 0 n P) (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, t ^ k * P.eval t =
      (k.descFactorial n : ℝ) / (2 ^ n * (n ! : ℝ)) *
        ∫ t in (-1 : ℝ)..1, t ^ (k - n) * (1 - t ^ 2) ^ n := by
  have hm : (-1 : ℝ) < 0 := by norm_num
  have e := hP.eq hm hm
  have h1 : (jacobiWeight hm hm).int (X ^ k * P) = (-1 : ℝ) ^ n / (2 ^ n * (n ! : ℝ)) *
      (jacobiWeight hm hm).int
        (X ^ k * rod (jacobiWeight hm hm).φ (jacobiWeight hm hm).ψ n 0) := by
    rw [← PearsonWeight.int_C_mul]
    refine congrArg (jacobiWeight hm hm).int ?_
    refine (congrArg (X ^ k * ·) e).trans ?_
    exact mul_left_comm _ _ _
  have h2 : ∫ t in (-1 : ℝ)..1, t ^ k * P.eval t = (jacobiWeight hm hm).int (X ^ k * P) := by
    rw [legendreWeight_int]
    simp only [eval_mul, eval_pow, eval_X]
  have h3 : ∫ t in (-1 : ℝ)..1, t ^ (k - n) * (1 - t ^ 2) ^ n =
      (jacobiWeight hm hm).int (X ^ (k - n) * (jacobiWeight hm hm).φ ^ n) := by
    rw [legendreWeight_int]
    simp only [jacobiWeight, eval_mul, eval_pow, eval_X, eval_sub, eval_one]
  have hs : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  rw [h2, h3, h1, PearsonWeight.int_mul_rod, iterate_derivative_X_pow_eq_C_mul, mul_assoc,
    PearsonWeight.int_C_mul]
  linear_combination ((k.descFactorial n : ℝ) / (2 ^ n * (n ! : ℝ)) *
    (jacobiWeight hm hm).int (X ^ (k - n) * (jacobiWeight hm hm).φ ^ n)) * hs

/-- The exponential series times a continuous function, integrated term by term. -/
theorem hasSum_integral_cexp_mul {g : ℝ → ℂ} (hg : Continuous g) (w : ℂ) :
    HasSum (fun k : ℕ => w ^ k / (k ! : ℂ) * ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ k * g t)
      (∫ t in (-1 : ℝ)..1, Complex.exp (w * t) * g t) := by
  have h : HasSum (fun k : ℕ => ∫ t in (-1 : ℝ)..1, w ^ k / (k ! : ℂ) * ((t : ℂ) ^ k * g t))
      (∫ t in (-1 : ℝ)..1, Complex.exp (w * t) * g t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k t => ‖w‖ ^ k / (k ! : ℝ) * ‖g t‖) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · have h1 : Continuous fun t : ℝ => w ^ k / (k ! : ℂ) * ((t : ℂ) ^ k * g t) := by fun_prop
      exact h1.aestronglyMeasurable
    · refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le (by norm_num)] at ht
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨ht.1.le, ht.2⟩))
    · exact Eventually.of_forall fun t _ => (Real.summable_pow_div_factorial ‖w‖).mul_right _
    · simp only [tsum_mul_right]
      exact (hg.norm.const_mul _).intervalIntegrable _ _
    · refine Eventually.of_forall fun t _ => ?_
      have h1 := NormedSpace.expSeries_div_hasSum_exp (w * (t : ℂ))
      rw [← Complex.exp_eq_exp_ℂ] at h1
      refine (h1.mul_right (g t)).congr_fun fun k => ?_
      rw [mul_pow]
      ring
  exact h.congr_fun fun k => (intervalIntegral.integral_const_mul _ _).symm

/-- The integral of `e^{wt} P_n(t)`, by Rodrigues' formula. -/
theorem integral_cexp_mul_legendre {n : ℕ} {P : ℝ[X]} (hP : IsJacobi 0 0 n P) (w : ℂ) :
    ∫ t in (-1 : ℝ)..1, Complex.exp (w * t) * ((P.eval t : ℝ) : ℂ) =
      w ^ n / (2 ^ n * (n ! : ℂ)) *
        ∫ t in (-1 : ℝ)..1, Complex.exp (w * t) * (((1 - t ^ 2) ^ n : ℝ) : ℂ) := by
  have hc1 : Continuous fun t : ℝ => ((P.eval t : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp P.continuous
  have hc2 : Continuous fun t : ℝ => (((1 - t ^ 2) ^ n : ℝ) : ℂ) := by fun_prop
  have hr (k : ℕ) (f : ℝ → ℝ) : ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ k * ((f t : ℝ) : ℂ) =
      ((∫ t in (-1 : ℝ)..1, t ^ k * f t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp
  have h1 := hasSum_integral_cexp_mul hc1 w
  have h2 := (hasSum_integral_cexp_mul hc2 w).mul_left (w ^ n / (2 ^ n * (n ! : ℂ)))
  have h3 : HasSum (fun k : ℕ => w ^ (k + n) / ((k + n)! : ℂ) *
      ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ (k + n) * ((P.eval t : ℝ) : ℂ))
      (w ^ n / (2 ^ n * (n ! : ℂ)) *
        ∫ t in (-1 : ℝ)..1, Complex.exp (w * t) * (((1 - t ^ 2) ^ n : ℝ) : ℂ)) := by
    refine h2.congr_fun fun k => ?_
    have h4 : ((k ! : ℕ) : ℂ) * ((k + n).descFactorial n : ℕ) = ((k + n)! : ℕ) := by
      have h5 := Nat.factorial_mul_descFactorial (Nat.le_add_left n k)
      rw [Nat.add_sub_cancel] at h5
      exact_mod_cast h5
    have h6 : ((k ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    have h7 : ((k + n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h8 : (((k + n).descFactorial n : ℕ) : ℂ) / ((k + n)! : ℂ) = ((k ! : ℕ) : ℂ)⁻¹ := by
      rw [div_eq_iff h7, ← h4, inv_mul_cancel_left₀ h6]
    rw [hr (k + n) fun t => P.eval t, hr k fun t => (1 - t ^ 2) ^ n,
      integral_pow_mul_legendre hP, Nat.add_sub_cancel]
    push_cast
    rw [pow_add]
    linear_combination (w ^ k * w ^ n / (2 ^ n * (n ! : ℂ)) *
      ((∫ t in (-1 : ℝ)..1, t ^ k * (1 - t ^ 2) ^ n : ℝ) : ℂ)) * h8
  have h9 := (hasSum_nat_add_iff (f := fun k : ℕ => w ^ k / (k ! : ℂ) *
    ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ k * ((P.eval t : ℝ) : ℂ)) n).1 h3
  have h10 : ∑ k ∈ Finset.range n, w ^ k / (k ! : ℂ) *
      ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ k * ((P.eval t : ℝ) : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hr k fun t => P.eval t, integral_pow_mul_legendre hP,
      Nat.descFactorial_of_lt (Finset.mem_range.1 hk), Nat.cast_zero, zero_div, zero_mul,
      Complex.ofReal_zero, mul_zero]
  rw [h10, add_zero] at h9
  exact h1.unique h9

/-! ## The spherical Bessel functions -/

private theorem ofReal_cpow_half {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := by
  have h : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx, h]

/-- The integral of `e^{irt} (1 - t^2)^n` has only the part with the cosine. -/
private theorem integral_cexp_eq_cos (n : ℕ) (r : ℝ) :
    ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * r * t) * (((1 - t ^ 2) ^ n : ℝ) : ℂ) =
      ((∫ t in (-1 : ℝ)..1, Real.cos (r * t) * (1 - t ^ 2) ^ n : ℝ) : ℂ) := by
  have h1 : ∫ t in (-1 : ℝ)..1, Real.sin (r * t) * (1 - t ^ 2) ^ n = 0 := by
    have h2 := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      fun t : ℝ => Real.sin (r * t) * (1 - t ^ 2) ^ n
    have h3 : (fun t : ℝ => Real.sin (r * -t) * (1 - (-t) ^ 2) ^ n) =
        fun t => -(Real.sin (r * t) * (1 - t ^ 2) ^ n) := by
      funext t
      rw [mul_neg, Real.sin_neg, neg_sq, neg_mul]
    rw [h3, intervalIntegral.integral_neg, neg_neg] at h2
    linarith
  have h4 (t : ℝ) : Complex.exp (Complex.I * r * t) * (((1 - t ^ 2) ^ n : ℝ) : ℂ) =
      ((Real.cos (r * t) * (1 - t ^ 2) ^ n : ℝ) : ℂ) +
        ((Real.sin (r * t) * (1 - t ^ 2) ^ n : ℝ) : ℂ) * Complex.I := by
    rw [show Complex.I * r * t = ((r * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_mul,
      Complex.ofReal_mul]
    ring
  have hc1 : Continuous fun t : ℝ => ((Real.cos (r * t) * (1 - t ^ 2) ^ n : ℝ) : ℂ) := by
    fun_prop
  have hc2 : Continuous fun t : ℝ =>
      ((Real.sin (r * t) * (1 - t ^ 2) ^ n : ℝ) : ℂ) * Complex.I := by fun_prop
  simp only [h4]
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, h1, Complex.ofReal_zero, zero_mul, add_zero]

/-- The integral of Poisson for `J_{n+1/2}` with the variable `t = cos θ`. -/
private theorem poisson_eq_cos (n : ℕ) (r : ℝ) :
    ∫ θ in (0 : ℝ)..π, Complex.cos (r * Real.cos θ) *
        (Real.sin θ : ℂ) ^ (2 * ((n : ℂ) + 1 / 2)) =
      ((∫ t in (-1 : ℝ)..1, Real.cos (r * t) * (1 - t ^ 2) ^ n : ℝ) : ℂ) := by
  have h1 := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π) (f := Real.cos)
    (f' := fun θ => -Real.sin θ) (g := fun t : ℝ => Real.cos (r * t) * (1 - t ^ 2) ^ n)
    (fun θ _ => Real.hasDerivAt_cos θ) (by fun_prop) (by fun_prop)
  rw [Real.cos_zero, Real.cos_pi] at h1
  have h2 : ∫ t in (-1 : ℝ)..1, Real.cos (r * t) * (1 - t ^ 2) ^ n =
      ∫ θ in (0 : ℝ)..π, Real.cos (r * Real.cos θ) * Real.sin θ ^ (2 * n + 1) := by
    rw [intervalIntegral.integral_symm 1 (-1), ← h1, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Function.comp_apply]
    rw [← Real.sin_sq, ← pow_mul, pow_succ]
    ring
  rw [h2, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [show 2 * ((n : ℂ) + 1 / 2) = ((2 * n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
  push_cast
  rfl

private theorem sphericalBessel_integral_pos (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (Complex.I * r) ^ n / (2 ^ n * (n ! : ℂ)) *
        ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * r * t) * (((1 - t ^ 2) ^ n : ℝ) : ℂ) =
      2 * Complex.I ^ n * sphericalBessel n r := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hr2 : (r : ℂ) / 2 ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') two_ne_zero
  have hν : -(1 / 2) < ((n : ℂ) + 1 / 2).re := by
    have h1 : ((n : ℂ) + 1 / 2).re = n + 1 / 2 := by simp
    rw [h1]
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h5 : ((π : ℂ) / (2 * r)) ^ (1 / 2 : ℂ) * ((r : ℂ) / 2) ^ ((n : ℂ) + 1 / 2) =
      ((√π : ℝ) : ℂ) / 2 * ((r : ℂ) / 2) ^ n := by
    have h6 : (π : ℂ) / (2 * r) = ((π / (2 * r) : ℝ) : ℂ) := by push_cast; rfl
    have h7 : (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) := by push_cast; rfl
    have h8 : √(π / (2 * r)) * √(r / 2) = √π / 2 := by
      rw [← Real.sqrt_mul (by positivity), show π / (2 * r) * (r / 2) = π / 2 ^ 2 by
        field_simp, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq zero_le_two]
    have h9 : ((√(π / (2 * r)) : ℝ) : ℂ) * ((√(r / 2) : ℝ) : ℂ) = ((√π : ℝ) : ℂ) / 2 := by
      rw [← Complex.ofReal_mul, h8]
      push_cast
      rfl
    rw [Complex.cpow_add _ _ hr2, Complex.cpow_natCast, h6, ofReal_cpow_half (by positivity), h7,
      ofReal_cpow_half (by positivity)]
    linear_combination ((r / 2 : ℝ) : ℂ) ^ n * h9
  have hG : Complex.Gamma ((n : ℂ) + 1 / 2 + 1 / 2) = (n ! : ℂ) := by
    rw [show (n : ℂ) + 1 / 2 + 1 / 2 = n + 1 by ring, Complex.Gamma_nat_eq_factorial]
  rw [sphericalBessel_eq n (Complex.ofReal_mem_slitPlane.2 hr), bsfn_poisson_integral hν,
    poisson_eq_cos, integral_cexp_eq_cos, hG]
  set K : ℂ := ((∫ t in (-1 : ℝ)..1, Real.cos (r * t) * (1 - t ^ 2) ^ n : ℝ) : ℂ)
  have h10 := mul_inv_cancel₀ hs
  rw [mul_pow, div_pow] at *
  linear_combination (-(2 * Complex.I ^ n * K / (((√π : ℝ) : ℂ) * (n ! : ℂ)))) * h5 -
    (Complex.I ^ n * K * (r : ℂ) ^ n / (2 ^ n * (n ! : ℂ))) * h10

/-- For `r ≥ 0` the spherical Bessel function `j_n(r)` is an integral of `e^{irt} (1 - t^2)^n`. -/
theorem sphericalBessel_integral (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (Complex.I * r) ^ n / (2 ^ n * (n ! : ℂ)) *
        ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * r * t) * (((1 - t ^ 2) ^ n : ℝ) : ℂ) =
      2 * Complex.I ^ n * sphericalBessel n r := by
  have hc0 : Continuous fun p : ℝ × ℝ =>
      Complex.exp (Complex.I * p.1 * p.2) * (((1 - p.2 ^ 2) ^ n : ℝ) : ℂ) := by fun_prop
  have hc1 : Continuous fun r : ℝ => ∫ t in (-1 : ℝ)..1,
      Complex.exp (Complex.I * r * t) * (((1 - t ^ 2) ^ n : ℝ) : ℂ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc0 (-1) 1
  have hc2 : Continuous fun r : ℝ => (Complex.I * r) ^ n / (2 ^ n * (n ! : ℂ)) := by fun_prop
  have hc3 : Continuous fun r : ℝ => 2 * Complex.I ^ n * sphericalBessel n r :=
    continuous_const.mul
      ((differentiable_sphericalBessel n).continuous.comp Complex.continuous_ofReal)
  have h1 : EqOn (fun r : ℝ => (Complex.I * r) ^ n / (2 ^ n * (n ! : ℂ)) *
      ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * r * t) * (((1 - t ^ 2) ^ n : ℝ) : ℂ))
      (fun r : ℝ => 2 * Complex.I ^ n * sphericalBessel n r) (Ioi 0) :=
    fun r hr => sphericalBessel_integral_pos n hr
  have h2 := h1.closure (hc2.mul hc1) hc3
  rw [closure_Ioi] at h2
  exact h2 hr

/-- A bound for the spherical Bessel functions. -/
theorem norm_sphericalBessel_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖sphericalBessel n r‖ ≤ (r / 2) ^ n / (n ! : ℝ) := by
  have h1 := congrArg norm (sphericalBessel_integral n hr)
  have h2 : ‖∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * r * t) *
      (((1 - t ^ 2) ^ n : ℝ) : ℂ)‖ ≤ 1 * |(1 : ℝ) - -1| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le (by norm_num)] at ht
    have h3 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h4 : 1 - t ^ 2 ≤ 1 := by linarith [sq_nonneg t]
    rw [norm_mul, show Complex.I * r * t = ((r * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg h3 n)]
    exact pow_le_one₀ h3 h4
  have h5 : |(1 : ℝ) - -1| = 2 := by norm_num
  rw [h5, one_mul] at h2
  rw [norm_mul, norm_mul, norm_mul, norm_div, norm_mul, norm_pow, norm_pow, norm_pow, norm_mul,
    Complex.norm_I, one_mul, one_pow, mul_one, Complex.norm_two, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg hr] at h1
  have h6 : 0 ≤ r ^ n / (2 ^ n * (n ! : ℝ)) := by positivity
  have h7 := mul_le_mul_of_nonneg_left h2 h6
  rw [h1] at h7
  rw [div_pow, div_div]
  linarith

/-! ## Functions with zero moments -/

private theorem eq_zero_of_moments_real {h : ℝ → ℝ} (hc : ContinuousOn h (Icc (-1) 1))
    (h0 : ∀ q : ℝ[X], ∫ t in (-1 : ℝ)..1, h t * q.eval t = 0) :
    ∀ t ∈ Icc (-1 : ℝ) 1, h t = 0 := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hu : uIcc (-1 : ℝ) 1 = Icc (-1) 1 := uIcc_of_le hle
  have hc' : ContinuousOn h (uIcc (-1) 1) := by rwa [hu]
  have hi2 : IntervalIntegrable (fun t => h t * h t) volume (-1) 1 :=
    (hc'.mul hc').intervalIntegrable
  set M := ∫ t in (-1 : ℝ)..1, |h t| with hM
  have hM0 : 0 ≤ M := intervalIntegral.integral_nonneg hle fun t _ => abs_nonneg _
  have key : ∀ ε : ℝ, 0 < ε → ∫ t in (-1 : ℝ)..1, h t * h t ≤ ε * M := by
    intro ε hε
    obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-1) 1 h hc ε hε
    have hiq : IntervalIntegrable (fun t => h t * q.eval t) volume (-1) 1 :=
      (hc'.mul q.continuous.continuousOn).intervalIntegrable
    have h1 : ∫ t in (-1 : ℝ)..1, h t * h t =
        ∫ t in (-1 : ℝ)..1, (h t * h t - h t * q.eval t) := by
      rw [intervalIntegral.integral_sub hi2 hiq, h0, sub_zero]
    rw [h1, hM, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hle (hi2.sub hiq)
      (hc'.abs.const_mul ε).intervalIntegrable fun t ht => ?_
    have h2 := (hq t ht).le
    rw [abs_sub_comm] at h2
    calc h t * h t - h t * q.eval t ≤ |h t * h t - h t * q.eval t| := le_abs_self _
      _ = |h t - q.eval t| * |h t| := by rw [← mul_sub, abs_mul, mul_comm]
      _ ≤ ε * |h t| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have h3 : ∫ t in (-1 : ℝ)..1, h t * h t ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h4 := key (ε / (M + 1)) (by positivity)
    have h5 : ε / (M + 1) * M ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  intro t ht
  by_contra hne
  have h6 : 0 < ∫ t in (-1 : ℝ)..1, h t * h t :=
    intervalIntegral.integral_pos (by norm_num) (hc.mul hc) (fun x _ => mul_self_nonneg _)
      ⟨t, ht, mul_self_pos.2 hne⟩
  exact absurd h3 (not_le.2 h6)

private theorem eq_zero_of_moments {D : ℝ → ℂ} (hD : ContinuousOn D (Icc (-1) 1))
    (h0 : ∀ q : ℝ[X], ∫ t in (-1 : ℝ)..1, D t * ((q.eval t : ℝ) : ℂ) = 0) :
    ∀ t ∈ Icc (-1 : ℝ) 1, D t = 0 := by
  have hu : uIcc (-1 : ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
  have hi (q : ℝ[X]) : IntervalIntegrable (fun t => D t * ((q.eval t : ℝ) : ℂ)) volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [hu]
    exact hD.mul (Complex.continuous_ofReal.comp q.continuous).continuousOn
  have hre := eq_zero_of_moments_real (h := fun t => (D t).re)
    (Complex.continuous_re.comp_continuousOn hD) fun q => by
      have h1 := Complex.reCLM.intervalIntegral_comp_comm (hi q)
      rw [h0, map_zero] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun t _ => ?_
      exact (Complex.re_mul_ofReal _ _).symm
  have him := eq_zero_of_moments_real (h := fun t => (D t).im)
    (Complex.continuous_im.comp_continuousOn hD) fun q => by
      have h1 := Complex.imCLM.intervalIntegral_comp_comm (hi q)
      rw [h0, map_zero] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun t _ => ?_
      exact (Complex.im_mul_ofReal _ _).symm
  exact fun t ht => Complex.ext (hre t ht) (him t ht)

/-! ## The expansion -/

private theorem legendre_orthogonal_lt {m n : ℕ} {P Q : ℝ[X]} (hP : IsJacobi 0 0 n P)
    (hQ : IsJacobi 0 0 m Q) (h : m < n) : ∫ t in (-1 : ℝ)..1, P.eval t * Q.eval t = 0 := by
  have h1 := hP.1.orthogonal Q
    (degree_lt_of_natDegree (by rw [hQ.1.natDegree_eq]; exact h))
  simp only [Real.rpow_zero, mul_one] at h1
  rwa [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]

private theorem legendre_orthogonal {m n : ℕ} {P Q : ℝ[X]} (hP : IsJacobi 0 0 n P)
    (hQ : IsJacobi 0 0 m Q) (h : n ≠ m) : ∫ t in (-1 : ℝ)..1, P.eval t * Q.eval t = 0 := by
  rcases h.lt_or_gt with h1 | h1
  · rw [← legendre_orthogonal_lt hQ hP h1]
    exact intervalIntegral.integral_congr fun t _ => mul_comm _ _
  · exact legendre_orthogonal_lt hP hQ h1

private theorem legendre_norm {n : ℕ} {P : ℝ[X]} (hP : IsJacobi 0 0 n P) :
    ∫ t in (-1 : ℝ)..1, P.eval t * P.eval t = 2 / (2 * n + 1) := by
  have h := (opol_norms n P).1 0 0 (by norm_num) (by norm_num) hP
  simp only [Real.rpow_zero, mul_one, add_zero, zero_add, Real.rpow_one] at h
  have h1 : ∫ t in (-1 : ℝ)..1, P.eval t * P.eval t = ∫ t in (-1 : ℝ)..1, P.eval t ^ 2 :=
    intervalIntegral.integral_congr fun t _ => (sq _).symm
  rw [h1]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h.2 h0, h0, Real.Gamma_one, Real.Gamma_two]
    norm_num
  · have h2 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    rw [h.1 h0, Real.Gamma_nat_eq_factorial, div_self (mul_ne_zero h2 h2), mul_one]

/-- The term of the expansion, with `t` for `cos θ`. -/
private noncomputable def waveTerm (P : ℕ → ℝ[X]) (n : ℕ) (r t : ℝ) : ℂ :=
  (2 * n + 1) * Complex.I ^ n * sphericalBessel n r * (((P n).eval t : ℝ) : ℂ)

private noncomputable def waveBound (R : ℝ) (n : ℕ) : ℝ :=
  (2 * n + 1) * ((|R| / 2) ^ n / (n ! : ℝ))

private theorem summable_waveBound (R : ℝ) : Summable (waveBound R) := by
  have h3 : ∀ n : ℕ, 2 * n + 1 ≤ 3 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      lia
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (Real.summable_pow_div_factorial (3 * (|R| / 2)))
  · rw [waveBound]
    positivity
  · have h4 : (2 * n + 1 : ℝ) ≤ 3 ^ n := by exact_mod_cast h3 n
    rw [waveBound, mul_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)

private theorem norm_waveTerm_le {P : ℕ → ℝ[X]} (hP : ∀ n, IsJacobi 0 0 n (P n)) {r R t : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (ht : t ∈ Icc (-1 : ℝ) 1) (n : ℕ) :
    ‖waveTerm P n r t‖ ≤ waveBound R n := by
  have h1 : ‖(2 * n + 1 : ℂ)‖ = 2 * n + 1 := by
    rw [show (2 * n + 1 : ℂ) = ((2 * n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast
    rfl
  have h2 : ‖sphericalBessel n r‖ ≤ (|R| / 2) ^ n / (n ! : ℝ) := by
    refine (norm_sphericalBessel_le n hr).trans ?_
    have h3 : r ≤ |R| := hrR.trans (le_abs_self R)
    gcongr
  rw [waveTerm, waveBound, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow,
    mul_one, h1, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (by positivity) (abs_legendre_le_one (hP n) ht)).trans ?_
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

private theorem integral_wave_mul {P : ℕ → ℝ[X]} (hP : ∀ n, IsJacobi 0 0 n (P n)) {r : ℝ}
    (hr : 0 ≤ r) (m : ℕ) :
    ∫ t in (-1 : ℝ)..1, (∑' n, waveTerm P n r t) * (((P m).eval t : ℝ) : ℂ) =
      2 * Complex.I ^ m * sphericalBessel m r := by
  have hu : uIoc (-1 : ℝ) 1 = Ioc (-1) 1 := uIoc_of_le (by norm_num)
  have hcP (n : ℕ) : Continuous fun t : ℝ => (((P n).eval t : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (P n).continuous
  have h1 : HasSum (fun n => ∫ t in (-1 : ℝ)..1, waveTerm P n r t * (((P m).eval t : ℝ) : ℂ))
      (∫ t in (-1 : ℝ)..1, (∑' n, waveTerm P n r t) * (((P m).eval t : ℝ) : ℂ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => waveBound r n) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
    · exact ((continuous_const.mul (hcP n)).mul (hcP m)).aestronglyMeasurable
    · refine Eventually.of_forall fun t ht => ?_
      rw [hu] at ht
      have ht' := Ioc_subset_Icc_self ht
      have h2 : ‖(((P m).eval t : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_legendre_le_one (hP m) ht'
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans
        (norm_waveTerm_le hP hr le_rfl ht' n)
    · exact Eventually.of_forall fun _ _ => summable_waveBound r
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t ht => ?_
      rw [hu] at ht
      exact (Summable.of_norm_bounded (summable_waveBound r)
        (norm_waveTerm_le hP hr le_rfl (Ioc_subset_Icc_self ht))).hasSum.mul_right _
  have h3 (n : ℕ) : ∫ t in (-1 : ℝ)..1, waveTerm P n r t * (((P m).eval t : ℝ) : ℂ) =
      (2 * n + 1) * Complex.I ^ n * sphericalBessel n r *
        ((∫ t in (-1 : ℝ)..1, (P n).eval t * (P m).eval t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [waveTerm]
    push_cast
    ring
  have h4 := hasSum_single (f := fun n =>
    ∫ t in (-1 : ℝ)..1, waveTerm P n r t * (((P m).eval t : ℝ) : ℂ)) m fun n hn => by
      rw [h3, legendre_orthogonal (hP n) (hP m) hn, Complex.ofReal_zero, mul_zero]
  have h5 : (2 * m + 1 : ℂ) ≠ 0 := by
    have h6 : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    push_cast at h6
    exact h6
  rw [h1.unique h4, h3, legendre_norm (hP m)]
  push_cast
  linear_combination (2 * Complex.I ^ m * sphericalBessel m r) * mul_inv_cancel₀ h5

private theorem tsum_waveTerm {P : ℕ → ℝ[X]} (hP : ∀ n, IsJacobi 0 0 n (P n)) {r t : ℝ}
    (hr : 0 ≤ r) (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∑' n, waveTerm P n r t = Complex.exp (Complex.I * r * t) := by
  have hu : uIcc (-1 : ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
  have hcP (n : ℕ) : Continuous fun t : ℝ => (((P n).eval t : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (P n).continuous
  have hS : ContinuousOn (fun t => ∑' n, waveTerm P n r t) (Icc (-1) 1) :=
    continuousOn_tsum (fun n => (continuous_const.mul (hcP n)).continuousOn)
      (summable_waveBound r) fun n t ht => norm_waveTerm_le hP hr le_rfl ht n
  have hE : Continuous fun t : ℝ => Complex.exp (Complex.I * r * t) := by fun_prop
  set D : ℝ → ℂ := fun t => Complex.exp (Complex.I * r * t) - ∑' n, waveTerm P n r t with hDdef
  have hD : ContinuousOn D (Icc (-1) 1) := hE.continuousOn.sub hS
  have hPm (m : ℕ) : ∫ t in (-1 : ℝ)..1, D t * (((P m).eval t : ℝ) : ℂ) = 0 := by
    have hi1 : IntervalIntegrable (fun t : ℝ => Complex.exp (Complex.I * r * t) *
        (((P m).eval t : ℝ) : ℂ)) volume (-1) 1 := (hE.mul (hcP m)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => (∑' n, waveTerm P n r t) *
        (((P m).eval t : ℝ) : ℂ)) volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [hu]
      exact hS.mul (hcP m).continuousOn
    simp only [hDdef, sub_mul]
    rw [intervalIntegral.integral_sub hi1 hi2, integral_wave_mul hP hr,
      integral_cexp_mul_legendre (hP m), sphericalBessel_integral m hr, sub_self]
  have hq (q : ℝ[X]) : ∫ t in (-1 : ℝ)..1, D t * ((q.eval t : ℝ) : ℂ) = 0 := by
    obtain ⟨c, hc⟩ := exists_sum_of_degree_lt (P := P) (n := q.natDegree + 1)
      (fun j _ => ⟨(hP j).1.natDegree_eq, fun h => by
        have h1 := legendre_norm (hP j)
        rw [h] at h1
        simp only [eval_zero, mul_zero, intervalIntegral.integral_zero] at h1
        have h2 : (0 : ℝ) < 2 / (2 * j + 1) := by positivity
        exact h2.ne h1⟩) (degree_lt_of_natDegree q.natDegree.lt_succ_self)
    have h1 (t : ℝ) : D t * ((q.eval t : ℝ) : ℂ) =
        ∑ j ∈ Finset.range (q.natDegree + 1), (c j : ℂ) * (D t * (((P j).eval t : ℝ) : ℂ)) := by
      have h2 : q.eval t = ∑ j ∈ Finset.range (q.natDegree + 1), c j * (P j).eval t := by
        have h3 := congrArg (eval t) hc
        simpa only [eval_finsetSum, eval_mul, eval_C] using h3
      rw [h2, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    simp only [h1]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, hPm, mul_zero]
    · intro j _
      refine ContinuousOn.intervalIntegrable ?_
      rw [hu]
      exact continuousOn_const.mul (hD.mul (hcP j).continuousOn)
  exact (sub_eq_zero.1 (eq_zero_of_moments hD hq t ht)).symm

/-- **Expansion of a plane wave.** For real `r ≥ 0` and real `θ`,
`e^{ir cos θ} = ∑_n (2n + 1) i^n j_n(r) P_n(cos θ)`, and the series converges uniformly in `θ`, and
uniformly for `r` in each interval `[0, R]`. The Legendre polynomial `P_n` is the Jacobi polynomial
with `α = β = 0`. -/
@[book "thm:bsfn-plane-wave"]
theorem bsfn_plane_wave {P : ℕ → ℝ[X]} (hP : ∀ n, IsJacobi 0 0 n (P n)) :
    (∀ r θ : ℝ, 0 ≤ r → HasSum (fun n : ℕ => (2 * n + 1) * Complex.I ^ n * sphericalBessel n r *
      (((P n).eval (Real.cos θ) : ℝ) : ℂ)) (Complex.exp (Complex.I * r * Real.cos θ))) ∧
    ∀ R : ℝ, TendstoUniformlyOn (fun (N : ℕ) (p : ℝ × ℝ) => ∑ n ∈ Finset.range N,
      (2 * n + 1) * Complex.I ^ n * sphericalBessel n p.1 *
        (((P n).eval (Real.cos p.2) : ℝ) : ℂ))
      (fun p => Complex.exp (Complex.I * p.1 * Real.cos p.2)) atTop (Icc 0 R ×ˢ univ) := by
  have hcos (θ : ℝ) : Real.cos θ ∈ Icc (-1 : ℝ) 1 := Real.cos_mem_Icc θ
  refine ⟨fun r θ hr => ?_, fun R => ?_⟩
  · rw [← tsum_waveTerm hP hr (hcos θ)]
    exact (Summable.of_norm_bounded (summable_waveBound r)
      (norm_waveTerm_le hP hr le_rfl (hcos θ))).hasSum
  · have h1 : TendstoUniformlyOn (fun (N : ℕ) (p : ℝ × ℝ) => ∑ n ∈ Finset.range N,
        waveTerm P n p.1 (Real.cos p.2)) (fun p => ∑' n, waveTerm P n p.1 (Real.cos p.2)) atTop
        (Icc 0 R ×ˢ univ) :=
      tendstoUniformlyOn_tsum_nat (summable_waveBound R) fun n p hp =>
        norm_waveTerm_le hP hp.1.1 hp.1.2 (hcos p.2) n
    exact h1.congr_right fun p hp => tsum_waveTerm hP hp.1.1 (hcos p.2)

end Math3.N23
