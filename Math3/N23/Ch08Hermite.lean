/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Math3.N23.Ch08Orthogonal
import Math3.Core

/-!
# N23 Chapter 8: Hermite polynomials and Mehler's formula

The part of the section on generating functions of Chapter 8 of N23 Special Functions, Asymptotics
and Approximation that is about the Hermite polynomials: the generating function, the integral, and
Mehler's formula. The polynomials have real coefficients, and `aeval x P` is the value of the real
polynomial `P` at the complex number `x`.
-/

namespace Math3.N23

open MeasureTheory Polynomial Set Filter Topology
open scoped Nat

/-! ## The recurrence -/

theorem rod_hermite_eq (j : ℕ) : ∀ k : ℕ,
    rod 1 (C 0 - C 2 * X) j k = rod 1 (C 0 - C 2 * X) j 0 := by
  induction j with
  | zero => intro k; rfl
  | succ j ih =>
    intro k
    rw [rod_succ, rod_succ, ih (k + 1), ih (0 + 1), derivative_one, mul_zero, mul_zero]

theorem rod_hermite_succ (j : ℕ) :
    rod 1 (C 0 - C 2 * X) (j + 1) 0 = -(C 2 * X * rod 1 (C 0 - C 2 * X) j 0) +
      derivative (rod 1 (C 0 - C 2 * X) j 0) := by
  rw [rod_succ, rod_hermite_eq j (0 + 1), derivative_one, C_0]
  ring

/-- `H_{n+1} = 2x H_n - H_n'`. -/
theorem IsHermite.succ_eq {n : ℕ} {P Q : ℝ[X]} (hP : IsHermite n P) (hQ : IsHermite (n + 1) Q) :
    Q = C 2 * X * P - derivative P := by
  rw [hQ.eq, hP.eq, rod_hermite_succ, derivative_C_mul, pow_succ, C_mul, C_neg, C_1]
  ring

theorem IsHermite.zero_eq {P : ℝ[X]} (hP : IsHermite 0 P) : P = 1 := by
  rw [hP.eq, rod_zero, pow_zero, C_1, mul_one]

section Sequence

variable {H : ℕ → ℝ[X]} (hH : ∀ n, IsHermite n (H n))

include hH

/-- `H_{n+1}' = 2(n+1) H_n`. -/
theorem hermite_derivative (n : ℕ) :
    derivative (H (n + 1)) = C (2 * ((n : ℝ) + 1)) * H n := by
  induction n with
  | zero =>
    rw [(hH 0).succ_eq (hH 1), (hH 0).zero_eq, derivative_one, sub_zero, mul_one, mul_one,
      derivative_C_mul, derivative_X, mul_one, Nat.cast_zero, zero_add, mul_one]
  | succ n ih =>
    have h1 := (hH (n + 1)).succ_eq (hH (n + 1 + 1))
    have h2 := (hH n).succ_eq (hH (n + 1))
    have h3 : derivative (H (n + 1 + 1)) = C 2 * H (n + 1) + C 2 * X * derivative (H (n + 1)) -
        derivative (derivative (H (n + 1))) := by
      rw [h1, derivative_sub, derivative_mul, derivative_C_mul, derivative_X, mul_one]
    rw [h3, ih, derivative_C_mul]
    have h4 : C 2 * H (n + 1) + C 2 * X * (C (2 * ((n : ℝ) + 1)) * H n) -
        C (2 * ((n : ℝ) + 1)) * derivative (H n) =
        C 2 * H (n + 1) + C (2 * ((n : ℝ) + 1)) * (C 2 * X * H n - derivative (H n)) := by ring
    rw [h4, ← h2, ← add_mul, ← C_add]
    congr 2
    push_cast
    ring

/-- `H_{n+2} = 2x H_{n+1} - 2(n+1) H_n`. -/
theorem hermite_recurrence (n : ℕ) :
    H (n + 2) = C 2 * X * H (n + 1) - C (2 * ((n : ℝ) + 1)) * H n := by
  rw [← hermite_derivative hH n]
  exact (hH (n + 1)).succ_eq (hH (n + 2))

theorem aeval_hermite_zero (x : ℂ) : aeval x (H 0) = 1 := by
  rw [(hH 0).zero_eq, map_one]

theorem aeval_hermite_one (x : ℂ) : aeval x (H 1) = 2 * x := by
  rw [(hH 0).succ_eq (hH 1), (hH 0).zero_eq, derivative_one, sub_zero, mul_one, map_mul, aeval_C,
    aeval_X, Complex.coe_algebraMap, Complex.ofReal_ofNat]

theorem aeval_hermite_add_two (x : ℂ) (n : ℕ) :
    aeval x (H (n + 2)) = 2 * x * aeval x (H (n + 1)) - 2 * ((n : ℂ) + 1) * aeval x (H n) := by
  rw [hermite_recurrence hH n, map_sub, map_mul, map_mul, map_mul, aeval_C, aeval_C, aeval_X,
    Complex.coe_algebraMap, Complex.ofReal_ofNat]
  push_cast
  ring

end Sequence

/-! ## The generating function -/

/-- The Taylor series of `r ↦ exp(2xr + ur^2)` for a sequence with the recurrence of its
coefficients. For `u = -1` they are the Hermite polynomials. -/
theorem hasSum_exp_quadratic {x u : ℂ} {J : ℕ → ℂ} (h0 : J 0 = 1) (h1 : J 1 = 2 * x)
    (h2 : ∀ n, J (n + 2) = 2 * x * J (n + 1) + 2 * u * ((n : ℂ) + 1) * J n) (r : ℂ) :
    HasSum (fun n => J n * r ^ n / n !) (Complex.exp (2 * x * r + u * r ^ 2)) := by
  set f : ℂ → ℂ := fun r => Complex.exp (2 * x * r + u * r ^ 2) with hf
  have hsm : ContDiff ℂ (⊤ : ℕ∞) f := by
    rw [hf]
    fun_prop
  have hD (n : ℕ) (z : ℂ) : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f z) z := by
    rw [iteratedDeriv_succ]
    exact (hsm.differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n)
      z).hasDerivAt
  have hlin (z : ℂ) : HasDerivAt (fun z : ℂ => 2 * x + 2 * u * z) (2 * u) z := by
    simpa using ((hasDerivAt_id z).const_mul (2 * u)).const_add (2 * x)
  have hone (z : ℂ) : iteratedDeriv 1 f z = (2 * x + 2 * u * z) * iteratedDeriv 0 f z := by
    rw [iteratedDeriv_one, iteratedDeriv_zero]
    have h3 : HasDerivAt (fun r : ℂ => 2 * x * r + u * r ^ 2) (2 * x + 2 * u * z) z := by
      have h4 := ((hasDerivAt_id z).const_mul (2 * x)).fun_add
        (((hasDerivAt_id z).fun_pow 2).const_mul u)
      refine h4.congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, mul_one]
      ring
    rw [h3.cexp.deriv, mul_comm]
  have key (n : ℕ) : ∀ z : ℂ, iteratedDeriv (n + 2) f z =
      (2 * x + 2 * u * z) * iteratedDeriv (n + 1) f z +
        2 * u * ((n : ℂ) + 1) * iteratedDeriv n f z := by
    induction n with
    | zero =>
      intro z
      have h3 : iteratedDeriv 1 f = fun z => (2 * x + 2 * u * z) * iteratedDeriv 0 f z :=
        funext hone
      have h4 : HasDerivAt (iteratedDeriv 1 f)
          (2 * u * iteratedDeriv 0 f z + (2 * x + 2 * u * z) * iteratedDeriv 1 f z) z := by
        rw [congrArg (fun g => HasDerivAt g _ z) h3]
        exact (hlin z).fun_mul (hD 0 z)
      rw [(hD 1 z).unique h4, Nat.cast_zero]
      ring
    | succ n ih =>
      intro z
      have h3 : iteratedDeriv (n + 2) f = fun z =>
          (2 * x + 2 * u * z) * iteratedDeriv (n + 1) f z +
            2 * u * ((n : ℂ) + 1) * iteratedDeriv n f z := funext ih
      have h4 : HasDerivAt (iteratedDeriv (n + 2) f)
          (2 * u * iteratedDeriv (n + 1) f z +
            (2 * x + 2 * u * z) * iteratedDeriv (n + 2) f z +
              2 * u * ((n : ℂ) + 1) * iteratedDeriv (n + 1) f z) z := by
        rw [congrArg (fun g => HasDerivAt g _ z) h3]
        exact ((hlin z).fun_mul (hD (n + 1) z)).fun_add ((hD n z).const_mul _)
      rw [(hD (n + 2) z).unique h4]
      push_cast
      ring
  have hJ (n : ℕ) : iteratedDeriv n f 0 = J n ∧ iteratedDeriv (n + 1) f 0 = J (n + 1) := by
    induction n with
    | zero =>
      have h3 : iteratedDeriv 0 f 0 = 1 := by
        rw [iteratedDeriv_zero, hf]
        simp
      refine ⟨h3.trans h0.symm, ?_⟩
      rw [zero_add, hone, h3, h1]
      ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [key n 0, ih.1, ih.2, h2]
      ring
  have hent : Differentiable ℂ f := hsm.differentiable (by simp)
  refine (Complex.hasSum_taylorSeries_of_entire hent 0 r).congr_fun fun n => ?_
  rw [(hJ n).1, sub_zero, smul_eq_mul, smul_eq_mul, div_eq_inv_mul]
  ring

/-- For all complex `x` and `r`, `∑ H_n(x) r^n / n! = e^{2xr - r^2}`.

Partial: this is part 3 of the theorem. Part 1 is `opol_generating_gegenbauer`, and part 2 is
`opol_generating_laguerre`. -/
@[book "thm:opol-generating"]
theorem opol_generating_hermite {H : ℕ → ℝ[X]} (hH : ∀ n, IsHermite n (H n)) (x r : ℂ) :
    HasSum (fun n => aeval x (H n) * (r ^ n / n !)) (Complex.exp (2 * x * r - r ^ 2)) := by
  have h := hasSum_exp_quadratic (x := x) (u := -1) (J := fun n => aeval x (H n))
    (aeval_hermite_zero hH x) (aeval_hermite_one hH x) (fun n => by
      rw [aeval_hermite_add_two hH x n]
      ring) r
  rw [neg_one_mul, ← sub_eq_add_neg] at h
  exact h.congr_fun fun n => (mul_div_assoc _ _ _).symm

/-! ## The majorant -/

/-- The polynomials with the recurrence of the Hermite polynomials and a plus sign. -/
noncomputable def hermiteMajorant (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * x
  | n + 2 => 2 * x * hermiteMajorant x (n + 1) + 2 * ((n : ℝ) + 1) * hermiteMajorant x n

theorem hermiteMajorant_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ hermiteMajorant x n ∧ 0 ≤ hermiteMajorant x (n + 1) := by
  induction n with
  | zero =>
    rw [zero_add, hermiteMajorant, hermiteMajorant]
    exact ⟨zero_le_one, by positivity⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [hermiteMajorant]
    have h1 := ih.1
    have h2 := ih.2
    positivity

theorem hasSum_hermiteMajorant (x r : ℝ) :
    HasSum (fun n => hermiteMajorant x n * r ^ n / n !) (Real.exp (2 * x * r + r ^ 2)) := by
  have h := hasSum_exp_quadratic (x := (x : ℂ)) (u := 1)
    (J := fun n => (hermiteMajorant x n : ℂ)) (by simp [hermiteMajorant])
    (by simp [hermiteMajorant]) (fun n => by
      rw [hermiteMajorant]
      push_cast
      ring) (r : ℂ)
  rw [one_mul] at h
  exact_mod_cast h

theorem norm_aeval_hermite_le {H : ℕ → ℝ[X]} (hH : ∀ n, IsHermite n (H n)) (x : ℂ) (n : ℕ) :
    ‖aeval x (H n)‖ ≤ hermiteMajorant ‖x‖ n ∧
      ‖aeval x (H (n + 1))‖ ≤ hermiteMajorant ‖x‖ (n + 1) := by
  induction n with
  | zero =>
    rw [zero_add, aeval_hermite_zero hH, aeval_hermite_one hH, hermiteMajorant, hermiteMajorant,
      norm_one, norm_mul, Complex.norm_ofNat]
    exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [aeval_hermite_add_two hH x n, hermiteMajorant]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left ih.2 (by positivity)
    · have h1 : ‖2 * ((n : ℂ) + 1)‖ = 2 * ((n : ℝ) + 1) := by
        have h2 : (2 * ((n : ℂ) + 1)) = ((2 * ((n : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
        rw [h2, Complex.norm_of_nonneg (by positivity)]
      rw [norm_mul, h1]
      exact mul_le_mul_of_nonneg_left ih.1 (by positivity)

/-! ## The integral -/

theorem integrable_eval_mul_gauss (p : ℂ[X]) :
    Integrable fun t : ℝ => p.eval (t : ℂ) * Complex.exp (-(t : ℂ) ^ 2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr (ae_of_all _ fun t => ?_)
    simp only [Pi.add_apply, eval_add, add_mul]
  | monomial n a =>
    have h := ((hermite_weight_integrable (X ^ n)).ofReal (𝕜 := ℂ)).const_mul a
    refine h.congr (ae_of_all _ fun t => ?_)
    simp only [eval_pow, eval_X, eval_monomial, RCLike.ofReal_mul, RCLike.ofReal_pow,
      Complex.coe_algebraMap, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]
    ring

theorem integrable_pow_mul_gauss (x : ℂ) (n : ℕ) :
    Integrable fun t : ℝ => (x + t * Complex.I) ^ n * Complex.exp (-(t : ℂ) ^ 2) := by
  refine (integrable_eval_mul_gauss ((C x + X * C Complex.I) ^ n)).congr (ae_of_all _ fun t => ?_)
  simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X]

theorem integrable_mul_pow_mul_gauss (x : ℂ) (n : ℕ) :
    Integrable fun t : ℝ => t * (x + t * Complex.I) ^ n * Complex.exp (-(t : ℂ) ^ 2) := by
  refine (integrable_eval_mul_gauss (X * (C x + X * C Complex.I) ^ n)).congr
    (ae_of_all _ fun t => ?_)
  simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X]

/-- The integral of `(x + it)^n e^{-t^2}`. -/
noncomputable def hermiteInt (x : ℂ) (n : ℕ) : ℂ :=
  ∫ t : ℝ, (x + t * Complex.I) ^ n * Complex.exp (-(t : ℂ) ^ 2)

theorem hermiteInt_zero (x : ℂ) : hermiteInt x 0 = ((√Real.pi : ℝ) : ℂ) := by
  have h : ∫ t : ℝ, Real.exp (-1 * t ^ 2) = √(Real.pi / 1) := integral_gaussian 1
  rw [div_one] at h
  rw [hermiteInt, ← h, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [pow_zero, one_mul]
  push_cast
  rw [neg_one_mul]

/-- Integration by parts. -/
theorem integral_mul_pow_mul_gauss (x : ℂ) (n : ℕ) :
    ∫ t : ℝ, t * (x + t * Complex.I) ^ n * Complex.exp (-(t : ℂ) ^ 2) =
      n * Complex.I / 2 * hermiteInt x (n - 1) := by
  have hd (t : ℝ) : HasDerivAt
      (fun t : ℝ => (x + t * Complex.I) ^ n * Complex.exp (-(t : ℂ) ^ 2))
      (n * Complex.I * ((x + t * Complex.I) ^ (n - 1) * Complex.exp (-(t : ℂ) ^ 2)) -
        2 * (t * (x + t * Complex.I) ^ n * Complex.exp (-(t : ℂ) ^ 2))) t := by
    have h1 : HasDerivAt (fun z : ℂ => x + z * Complex.I) Complex.I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const Complex.I).const_add x
    have h2 : HasDerivAt (fun z : ℂ => -z ^ 2) (-(2 * (t : ℂ))) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).fun_pow 2).fun_neg
    have h3 := ((h1.fun_pow n).fun_mul h2.cexp).comp_ofReal
    refine h3.congr_deriv ?_
    ring
  have h1 := (integrable_pow_mul_gauss x (n - 1)).const_mul (n * Complex.I)
  have h2 := (integrable_mul_pow_mul_gauss x n).const_mul (2 : ℂ)
  have h3 := integral_eq_zero_of_hasDerivAt_of_integrable hd (h1.sub h2)
    (integrable_pow_mul_gauss x n)
  rw [integral_sub h1 h2, integral_const_mul, integral_const_mul] at h3
  rw [hermiteInt]
  linear_combination -h3 / 2

theorem hermiteInt_succ (x : ℂ) (n : ℕ) :
    hermiteInt x (n + 1) = x * hermiteInt x n - n / 2 * hermiteInt x (n - 1) := by
  have h1 := (integrable_pow_mul_gauss x n).const_mul x
  have h2 := (integrable_mul_pow_mul_gauss x n).const_mul Complex.I
  have h3 : hermiteInt x (n + 1) =
      ∫ t : ℝ, (x * ((x + t * Complex.I) ^ n * Complex.exp (-(t : ℂ) ^ 2)) +
        Complex.I * (t * (x + t * Complex.I) ^ n * Complex.exp (-(t : ℂ) ^ 2))) := by
    rw [hermiteInt]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    ring
  rw [h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_mul_pow_mul_gauss, ← hermiteInt]
  linear_combination (n * hermiteInt x (n - 1) / 2) * Complex.I_sq

theorem aeval_hermite_eq_integral {H : ℕ → ℝ[X]} (hH : ∀ n, IsHermite n (H n)) (x : ℂ) (n : ℕ) :
    aeval x (H n) = 2 ^ n / ((√Real.pi : ℝ) : ℂ) * hermiteInt x n ∧
      aeval x (H (n + 1)) = 2 ^ (n + 1) / ((√Real.pi : ℝ) : ℂ) * hermiteInt x (n + 1) := by
  have hpi : ((√Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  induction n with
  | zero =>
    rw [hermiteInt_succ, hermiteInt_zero, aeval_hermite_zero hH, zero_add, aeval_hermite_one hH]
    refine ⟨?_, ?_⟩
    · field_simp
    · rw [Nat.cast_zero]
      field_simp
      ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := hermiteInt_succ x (n + 1)
    rw [Nat.add_sub_cancel] at h1
    rw [aeval_hermite_add_two hH x n, ih.1, ih.2, h1]
    push_cast
    ring

/-- For all complex `x` and all `n`, `H_n(x) = 2^n/√π ∫ (x + it)^n e^{-t^2} dt`. For `s ≥ 0` we have
`∑ |H_n(x)| s^n / n! ≤ e^{2|x|s + s^2}`. The series converges. -/
@[book "lem:opol-hermite-integral"]
theorem opol_hermite_integral {H : ℕ → ℝ[X]} (hH : ∀ n, IsHermite n (H n)) (x : ℂ) :
    (∀ n, Integrable (fun t : ℝ => (x + t * Complex.I) ^ n * Complex.exp (-(t : ℂ) ^ 2)) ∧
      aeval x (H n) = 2 ^ n / ((√Real.pi : ℝ) : ℂ) *
        ∫ t : ℝ, (x + t * Complex.I) ^ n * Complex.exp (-(t : ℂ) ^ 2)) ∧
    ∀ s : ℝ, 0 ≤ s → Summable (fun n => ‖aeval x (H n)‖ * (s ^ n / n !)) ∧
      ∑' n, ‖aeval x (H n)‖ * (s ^ n / n !) ≤ Real.exp (2 * ‖x‖ * s + s ^ 2) := by
  refine ⟨fun n => ⟨integrable_pow_mul_gauss x n, (aeval_hermite_eq_integral hH x n).1⟩,
    fun s hs => ?_⟩
  have h1 := hasSum_hermiteMajorant ‖x‖ s
  have h2 (n : ℕ) : ‖aeval x (H n)‖ * (s ^ n / n !) ≤ hermiteMajorant ‖x‖ n * s ^ n / n ! := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (norm_aeval_hermite_le hH x n).1 (by positivity)
  have h3 : Summable fun n => ‖aeval x (H n)‖ * (s ^ n / n !) :=
    Summable.of_nonneg_of_le (fun n => by positivity) h2 h1.summable
  refine ⟨h3, ?_⟩
  rw [← h1.tsum_eq]
  exact h3.tsum_le_tsum h2 h1.summable

/-! ## Mehler's formula -/

/-- A Gaussian function with a linear term in `|t|` is integrable. -/
theorem integrable_exp_abs_sub_sq (c d : ℝ) {b : ℝ} (hb : 0 < b) :
    Integrable fun t : ℝ => Real.exp (d + c * |t| - b * t ^ 2) := by
  have h1 := (integrable_exp_neg_mul_sq (half_pos hb)).const_mul (Real.exp (d + c ^ 2 / (2 * b)))
  refine h1.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : c ^ 2 / (2 * b) - c * |t| + b / 2 * t ^ 2 = (c - b * |t|) ^ 2 / (2 * b) := by
    rw [← sq_abs t]
    field_simp
    ring
  have h3 : 0 ≤ (c - b * |t|) ^ 2 / (2 * b) := by positivity
  linarith

theorem one_sub_sq_re_pos {r : ℂ} (hr : ‖r‖ < 1) : 0 < (1 - r ^ 2).re := by
  have h1 : (r ^ 2).re ≤ ‖r ^ 2‖ := Complex.re_le_norm _
  rw [norm_pow] at h1
  have h2 : ‖r‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hr two_ne_zero
  rw [Complex.sub_re, Complex.one_re]
  linarith

/-- The integral at the end of the proof. -/
theorem integral_mehler {r : ℂ} (hr : ‖r‖ < 1) (x y : ℂ) :
    ∫ t : ℝ, Complex.exp (2 * y * (r * (x + t * Complex.I)) - (r * (x + t * Complex.I)) ^ 2) *
        Complex.exp (-(t : ℂ) ^ 2) =
      ((√Real.pi : ℝ) : ℂ) * (1 / (1 - r ^ 2) ^ (1 / 2 : ℂ) *
        Complex.exp ((2 * x * y * r - (x ^ 2 + y ^ 2) * r ^ 2) / (1 - r ^ 2))) := by
  have hre := one_sub_sq_re_pos hr
  have h0 : (1 - r ^ 2) ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hre
    exact lt_irrefl _ hre
  have h1 := integral_cexp_quadratic (b := -(1 - r ^ 2)) (by
    rw [Complex.neg_re]
    exact neg_neg_of_pos hre) (2 * r * (y - r * x) * Complex.I) (2 * x * y * r - r ^ 2 * x ^ 2)
  have h2 : ∀ t : ℝ, Complex.exp (2 * y * (r * (x + t * Complex.I)) -
      (r * (x + t * Complex.I)) ^ 2) * Complex.exp (-(t : ℂ) ^ 2) =
      Complex.exp (-(1 - r ^ 2) * (t : ℂ) ^ 2 + 2 * r * (y - r * x) * Complex.I * t +
        (2 * x * y * r - r ^ 2 * x ^ 2)) := by
    intro t
    rw [← Complex.exp_add]
    congr 1
    linear_combination (-(r ^ 2 * (t : ℂ) ^ 2)) * Complex.I_sq
  rw [integral_congr_ae (ae_of_all _ h2), h1, neg_neg]
  have h3 : ((Real.pi : ℂ) / (1 - r ^ 2)) ^ (1 / 2 : ℂ) =
      ((√Real.pi : ℝ) : ℂ) * (1 / (1 - r ^ 2) ^ (1 / 2 : ℂ)) := by
    have harg : (1 - r ^ 2).arg ≠ Real.pi := by
      intro h
      have := (Complex.arg_eq_pi_iff.1 h).1
      linarith
    rw [div_eq_mul_inv, Complex.cpow_def_of_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) (inv_ne_zero h0)),
      Complex.log_ofReal_mul Real.pi_pos (inv_ne_zero h0), add_mul, Complex.exp_add,
      ← Complex.cpow_def_of_ne_zero (inv_ne_zero h0), Complex.inv_cpow _ _ harg, one_div,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos]
    push_cast
    ring_nf
  rw [h3, mul_assoc]
  congr 3
  have h4 : (4 * -(1 - r ^ 2)) ≠ 0 := mul_ne_zero (by norm_num) (neg_ne_zero.2 h0)
  have h5 : (2 * r * (y - r * x) * Complex.I) ^ 2 / (4 * -(1 - r ^ 2)) =
      r ^ 2 * (y - r * x) ^ 2 / (1 - r ^ 2) := by
    rw [div_eq_div_iff h4 h0]
    linear_combination (4 * r ^ 2 * (y - r * x) ^ 2 * (1 - r ^ 2)) * Complex.I_sq
  rw [h5, eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0]
  ring

/-- Let `|r| < 1`. For all complex `x` and `y`,
`∑ H_n(x) H_n(y) / (2^n n!) r^n = (1 - r^2)^{-1/2} exp((2xyr - (x^2 + y^2) r^2) / (1 - r^2))`. The
series converges absolutely, and the root is the principal root. -/
@[book "thm:opol-mehler"]
theorem opol_mehler {H : ℕ → ℝ[X]} (hH : ∀ n, IsHermite n (H n)) {r : ℂ} (hr : ‖r‖ < 1)
    (x y : ℂ) :
    Summable (fun n => ‖aeval x (H n) * aeval y (H n) / (2 ^ n * n !) * r ^ n‖) ∧
      HasSum (fun n => aeval x (H n) * aeval y (H n) / (2 ^ n * n !) * r ^ n)
        (1 / (1 - r ^ 2) ^ (1 / 2 : ℂ) *
          Complex.exp ((2 * x * y * r - (x ^ 2 + y ^ 2) * r ^ 2) / (1 - r ^ 2))) := by
  have hpi : ((√Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  set F : ℕ → ℝ → ℂ := fun n t =>
    aeval y (H n) * ((r * (x + t * Complex.I)) ^ n / n !) * Complex.exp (-(t : ℂ) ^ 2) with hF
  set s : ℝ → ℝ := fun t => ‖r‖ * (‖x‖ + |t|) with hs
  set B : ℕ → ℝ → ℝ := fun n t =>
    hermiteMajorant ‖y‖ n * s t ^ n / n ! * Real.exp (-t ^ 2) with hB
  have hBsum (t : ℝ) :
      HasSum (fun n => B n t) (Real.exp (2 * ‖y‖ * s t + s t ^ 2) * Real.exp (-t ^ 2)) :=
    (hasSum_hermiteMajorant ‖y‖ (s t)).mul_right _
  have hFB (n : ℕ) (t : ℝ) : ‖F n t‖ ≤ B n t := by
    have h1 : ‖Complex.exp (-(t : ℂ) ^ 2)‖ = Real.exp (-t ^ 2) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        Complex.norm_of_nonneg (Real.exp_pos _).le]
    have h2 : ‖r * (x + t * Complex.I)‖ ≤ s t := by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq ?_) (norm_nonneg _)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    simp only [hF, hB]
    rw [norm_mul, h1, norm_mul, norm_div, norm_pow, Complex.norm_natCast, mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine mul_le_mul (norm_aeval_hermite_le hH y n).1 ?_ (by positivity)
      (hermiteMajorant_nonneg (norm_nonneg y) n).1
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 n) (by positivity)
  have hBint : Integrable fun t => ∑' n, B n t := by
    have hb : 0 < 1 - ‖r‖ ^ 2 := sub_pos.2 (pow_lt_one₀ (norm_nonneg _) hr two_ne_zero)
    refine (integrable_exp_abs_sub_sq (2 * ‖y‖ * ‖r‖ + 2 * ‖r‖ ^ 2 * ‖x‖)
      (2 * ‖y‖ * ‖r‖ * ‖x‖ + ‖r‖ ^ 2 * ‖x‖ ^ 2) hb).congr (ae_of_all _ fun t => ?_)
    change Real.exp _ = ∑' n, B n t
    rw [(hBsum t).tsum_eq, ← Real.exp_add]
    congr 1
    simp only [hs]
    linear_combination (-‖r‖ ^ 2) * sq_abs t
  have hFsum (t : ℝ) : HasSum (fun n => F n t)
      (Complex.exp (2 * y * (r * (x + t * Complex.I)) - (r * (x + t * Complex.I)) ^ 2) *
        Complex.exp (-(t : ℂ) ^ 2)) :=
    (opol_generating_hermite hH y (r * (x + t * Complex.I))).mul_right _
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    Continuous.aestronglyMeasurable (by simp only [hF]; fun_prop)
  have key := hasSum_integral_of_dominated_convergence B hmeas
    (fun n => ae_of_all _ (hFB n)) (ae_of_all _ fun t => (hBsum t).summable) hBint
    (ae_of_all _ hFsum)
  rw [integral_mehler hr x y] at key
  have hint (n : ℕ) : ∫ t, F n t = ((√Real.pi : ℝ) : ℂ) *
      (aeval x (H n) * aeval y (H n) / (2 ^ n * n !) * r ^ n) := by
    have h1 : ∀ t, F n t = aeval y (H n) * r ^ n / n ! *
        ((x + t * Complex.I) ^ n * Complex.exp (-(t : ℂ) ^ 2)) := by
      intro t
      simp only [hF]
      rw [mul_pow]
      ring
    rw [integral_congr_ae (ae_of_all _ h1), integral_const_mul, ← hermiteInt,
      (aeval_hermite_eq_integral hH x n).1]
    have h2 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
  have h2 : HasSum (fun n => aeval x (H n) * aeval y (H n) / (2 ^ n * n !) * r ^ n)
      (1 / (1 - r ^ 2) ^ (1 / 2 : ℂ) *
        Complex.exp ((2 * x * y * r - (x ^ 2 + y ^ 2) * r ^ 2) / (1 - r ^ 2))) := by
    rw [← hasSum_mul_left_iff hpi]
    exact key.congr_fun fun n => (hint n).symm
  exact ⟨h2.summable.norm, h2⟩

end Math3.N23
