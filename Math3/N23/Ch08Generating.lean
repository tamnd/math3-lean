/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.PowerSeries.Derivative
import Math3.N23.Ch07Continuation
import Math3.N23.Ch08Classical
import Math3.Core

/-!
# N23 Chapter 8: The generating functions of Gegenbauer and Laguerre

Two parts of the theorem on generating functions from Chapter 8 of N23 Special Functions,
Asymptotics and Approximation. The part for the Hermite polynomials is in `Ch08Hermite`.

For the Laguerre polynomials the coefficients are known, and the sum is a double series. For the
Gegenbauer polynomials the product of two binomial series satisfies the recurrence of three terms of
the polynomials.
-/

namespace Math3.N23

open Polynomial Finset
open scoped Nat

/-- The rising factorial `(x)_n` as a complex number. -/
local notation "⟪" x "⟫_" n:max => Polynomial.eval x (ascPochhammer ℂ n)

/-! ## Double series -/

/-- A double series, summed over the diagonals. -/
theorem hasSum_antidiagonal {f : ℕ × ℕ → ℂ} {S : ℂ} (h : HasSum f S) :
    HasSum (fun n => ∑ p ∈ antidiagonal n, f p) S := by
  have h1 := (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 h
  refine h1.sigma fun n => ?_
  rw [← Finset.sum_coe_sort]
  exact hasSum_fintype fun p : antidiagonal n => f p

theorem ofReal_ascPochhammer_eval (n : ℕ) (a : ℝ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = ⟪(a : ℂ)⟫_n := by
  have h1 := eval₂_at_apply (p := ascPochhammer ℝ n) Complex.ofRealHom a
  rw [← eval_map, ascPochhammer_map] at h1
  exact h1.symm

/-- The binomial series with a real exponent. -/
theorem hasSum_one_sub_rpow_neg (a : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval a / n ! * r ^ n) ((1 - r) ^ (-a)) := by
  have h1 := hasSum_one_sub_cpow_neg (a : ℂ) (x := (r : ℂ))
    (by rwa [Complex.norm_real, Real.norm_eq_abs])
  have h2 : (0 : ℝ) ≤ 1 - r := by linarith [(abs_lt.1 hr).2]
  have h3 : (1 - (r : ℂ)) ^ (-(a : ℂ)) = (((1 - r) ^ (-a) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow h2, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg]
  rw [h3] at h1
  refine Complex.hasSum_ofReal.1 (h1.congr_fun fun n => ?_)
  rw [Complex.ofReal_mul, Complex.ofReal_div, ofReal_ascPochhammer_eval, Complex.ofReal_natCast,
    Complex.ofReal_pow]

/-! ## The Laguerre polynomials -/

/-- The terms of the double series of the Laguerre polynomials. -/
noncomputable def laguerreTerm (α : ℝ) (x r : ℂ) (p : ℕ × ℕ) : ℂ :=
  (-(x * r)) ^ p.1 / p.1 ! * (⟪(α : ℂ) + p.1 + 1⟫_p.2 / p.2 ! * r ^ p.2)

theorem summable_laguerreTerm {α : ℝ} (hα : -1 < α) (x : ℂ) {r : ℂ} (hr : ‖r‖ < 1) :
    Summable (laguerreTerm α x r) := by
  have hr' : |‖r‖| < 1 := by rwa [abs_norm]
  have h1r : (0 : ℝ) < 1 - ‖r‖ := by linarith
  have hpos (k : ℕ) : 0 < α + k + 1 := by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have hnorm (k m : ℕ) : ‖laguerreTerm α x r (k, m)‖ = (‖x‖ * ‖r‖) ^ k / k ! *
      ((ascPochhammer ℝ m).eval (α + k + 1) / m ! * ‖r‖ ^ m) := by
    have h1 : ⟪(α : ℂ) + k + 1⟫_m = (((ascPochhammer ℝ m).eval (α + k + 1) : ℝ) : ℂ) := by
      rw [ofReal_ascPochhammer_eval]
      push_cast
      rfl
    rw [laguerreTerm]
    simp only
    rw [h1, norm_mul, norm_mul, norm_div, norm_div, norm_pow, norm_pow, norm_neg, norm_mul,
      Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_of_nonneg (ascPochhammer_pos m _ (hpos k)).le]
  have hin (k : ℕ) : HasSum (fun m => ‖laguerreTerm α x r (k, m)‖)
      ((‖x‖ * ‖r‖) ^ k / k ! * (1 - ‖r‖) ^ (-(α + k + 1))) :=
    ((hasSum_one_sub_rpow_neg (α + k + 1) hr').mul_left _).congr_fun fun m => hnorm k m
  refine Summable.of_norm ?_
  refine (summable_prod_of_nonneg fun p => norm_nonneg _).2 ⟨fun k => (hin k).summable, ?_⟩
  have h2 := (Real.summable_pow_div_factorial (‖x‖ * ‖r‖ / (1 - ‖r‖))).mul_left
    ((1 - ‖r‖) ^ (-(α + 1)))
  refine h2.congr fun k => ?_
  rw [(hin k).tsum_eq, show -(α + k + 1) = -(α + 1) - k by ring,
    Real.rpow_sub_natCast h1r.ne', div_pow]
  ring

/-- *Generating functions.* Let `α > -1`, `x ∈ ℂ`, and let `r` be complex with `|r| < 1`. Then, with
the principal power, `∑_n L_n^{(α)}(x) r^n = (1 - r)^{-α - 1} e^{-x r / (1 - r)}`.

Partial: This is part 2 of the theorem. Part 1 is `opol_generating_gegenbauer`, and part 3 is
`opol_generating_hermite`. -/
@[book "thm:opol-generating"]
theorem opol_generating_laguerre {α : ℝ} (hα : -1 < α) {P : ℕ → ℝ[X]}
    (hP : ∀ n, IsLaguerre α n (P n)) (x : ℂ) {r : ℂ} (hr : ‖r‖ < 1) :
    HasSum (fun n => aeval x (P n) * r ^ n)
      ((1 - r) ^ (-(α : ℂ) - 1) * Complex.exp (-(x * r) / (1 - r))) := by
  have h1r : (1 - r : ℂ) ≠ 0 := by
    refine sub_ne_zero.2 fun h => ?_
    rw [← h, norm_one] at hr
    exact lt_irrefl _ hr
  have hs := (summable_laguerreTerm hα x hr).hasSum
  have hin (k : ℕ) : HasSum (fun m => laguerreTerm α x r (k, m))
      ((1 - r) ^ (-(α : ℂ) - 1) * ((-(x * r) / (1 - r)) ^ k / k !)) := by
    have h1 := (hasSum_one_sub_cpow_neg ((α : ℂ) + k + 1) hr).mul_left ((-(x * r)) ^ k / (k ! : ℂ))
    have h2 : (-(x * r)) ^ k / (k ! : ℂ) * (1 - r) ^ (-((α : ℂ) + k + 1)) =
        (1 - r) ^ (-(α : ℂ) - 1) * ((-(x * r) / (1 - r)) ^ k / k !) := by
      rw [show -((α : ℂ) + k + 1) = -(α : ℂ) - 1 - k by ring, Complex.cpow_sub _ _ h1r,
        Complex.cpow_natCast, div_pow]
      ring
    rw [h2] at h1
    exact h1
  have h3 := (NormedSpace.expSeries_div_hasSum_exp (-(x * r) / (1 - r))).mul_left
    ((1 - r) ^ (-(α : ℂ) - 1))
  rw [← Complex.exp_eq_exp_ℂ] at h3
  rw [(hs.prod_fiberwise hin).unique h3] at hs
  refine (hasSum_antidiagonal hs).congr_fun fun n => ?_
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, aeval_eq_sum_range, (hP n).1.natDegree_eq,
    sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  have h4 : (((ascPochhammer ℝ (n - k)).eval (α + k + 1) : ℝ) : ℂ) = ⟪(α : ℂ) + k + 1⟫_(n - k) := by
    rw [ofReal_ascPochhammer_eval]
    push_cast
    rfl
  rw [coeff_laguerre hα (hP n) k (n - k) (by lia), laguerreTerm, Complex.real_smul]
  simp only
  rw [← h4, neg_pow (x * r), mul_pow]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, pow_add]
  push_cast
  ring

/-! ## The recurrence of the Gegenbauer polynomials -/

/-- The Gegenbauer polynomials from their recurrence of three terms. -/
noncomputable def geg (lam : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 2 * C lam * X
  | n + 2 => C ((n : ℝ) + 2)⁻¹ * (2 * ((n : ℝ[X]) + 1 + C lam) * X * geg lam (n + 1) -
      ((n : ℝ[X]) + 2 * C lam) * geg lam n)

theorem natCast_add_two_ne_zero (n : ℕ) : (n : ℝ[X]) + 2 ≠ 0 := by
  have h : ((n + 2 : ℕ) : ℝ[X]) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  simpa using h

theorem geg_rec (lam : ℝ) (n : ℕ) :
    ((n : ℝ[X]) + 2) * geg lam (n + 2) = 2 * ((n : ℝ[X]) + 1 + C lam) * X * geg lam (n + 1) -
      ((n : ℝ[X]) + 2 * C lam) * geg lam n := by
  have h1 : (n : ℝ[X]) + 2 = C ((n : ℝ) + 2) := by
    rw [C_add, map_natCast, map_ofNat]
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [geg, h1, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h2, C_1, one_mul]

/-- The two formulas for the derivatives. -/
theorem geg_derivative (lam : ℝ) (n : ℕ) :
    (1 - X ^ 2) * derivative (geg lam (n + 1)) =
      ((n : ℝ[X]) + 2 * C lam) * geg lam n - ((n : ℝ[X]) + 1) * X * geg lam (n + 1) ∧
    (1 - X ^ 2) * derivative (geg lam n) =
      ((n : ℝ[X]) + 2 * C lam) * X * geg lam n - ((n : ℝ[X]) + 1) * geg lam (n + 1) := by
  induction n with
  | zero =>
    have h : derivative (geg lam 1) = 2 * C lam := by
      rw [geg, derivative_mul, derivative_mul, derivative_ofNat, derivative_C, derivative_X]
      ring
    rw [zero_add, h, geg, geg, derivative_one, Nat.cast_zero]
    constructor <;> ring
  | succ n ih =>
    obtain ⟨hA, hB⟩ := ih
    have hrec := geg_rec lam n
    have hder := congrArg derivative hrec
    simp only [derivative_mul, derivative_sub, derivative_add, derivative_natCast,
      derivative_ofNat, derivative_one, derivative_C, derivative_X] at hder
    rw [show n + 1 + 1 = n + 2 from rfl, Nat.cast_add, Nat.cast_one]
    constructor
    · refine mul_left_cancel₀ (natCast_add_two_ne_zero n) ?_
      linear_combination (1 - X ^ 2) * hder + 2 * ((n : ℝ[X]) + 1 + C lam) * X * hA -
        ((n : ℝ[X]) + 2 * C lam) * hB + ((n : ℝ[X]) + 2) * X * hrec
    · linear_combination hA + hrec

theorem one_sub_X_sq_ne_zero : (1 - X ^ 2 : ℝ[X]) ≠ 0 := fun h => by
  have h1 := congrArg (eval 0) h
  simp at h1

theorem geg_ode (lam : ℝ) (n : ℕ) :
    (1 - X ^ 2) * derivative (derivative (geg lam n)) -
      (2 * C lam + 1) * X * derivative (geg lam n) +
        (n : ℝ[X]) * ((n : ℝ[X]) + 2 * C lam) * geg lam n = 0 := by
  obtain ⟨hA, hB⟩ := geg_derivative lam n
  have hB' := congrArg derivative hB
  simp only [derivative_mul, derivative_sub, derivative_add, derivative_natCast, derivative_X_sq,
    derivative_ofNat, derivative_one, derivative_C, derivative_X] at hB'
  have e : (C 2 : ℝ[X]) = 2 := map_ofNat C 2
  rw [e] at hB'
  refine mul_left_cancel₀ one_sub_X_sq_ne_zero ?_
  linear_combination (1 - X ^ 2) * hB' + ((n : ℝ[X]) + 1) * X * hB - ((n : ℝ[X]) + 1) * hA

theorem geg_eval_one (lam : ℝ) (n : ℕ) :
    (geg lam n).eval 1 = (ascPochhammer ℝ n).eval (2 * lam) / n ! := by
  induction n with
  | zero => simp [geg]
  | succ n ih =>
    have h1 := congrArg (eval 1) (geg_derivative lam n).2
    simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_natCast, eval_C,
      eval_ofNat, one_pow, sub_self, zero_mul, mul_one] at h1
    rw [ih] at h1
    have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h3 : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    field_simp at h1 ⊢
    linear_combination h1

/-- The Gegenbauer polynomials satisfy the recurrence, as functions on `ℂ`. -/
theorem IsGegenbauer.aeval_eq {lam : ℝ} (hlam : -(1 / 2) < lam) {n : ℕ} {P : ℝ[X]}
    (hP : IsGegenbauer lam n P) (x : ℂ) : aeval x P = aeval x (geg lam n) := by
  have hα : -1 < lam - 1 / 2 := by linarith
  have h1 : IsOrthogonalOfDegree (jacobiWeight hα hα).S (jacobiWeight hα hα).w n P := by
    refine ⟨hP.1.natDegree_eq, fun q hq => ?_⟩
    refine Eq.trans ?_ (hP.1.orthogonal q hq)
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    change P.eval x * q.eval x * ((1 - x) ^ (lam - 1 / 2) * (1 + x) ^ (lam - 1 / 2)) =
      P.eval x * q.eval x * (1 - x ^ 2) ^ (lam - 1 / 2)
    rw [← Real.mul_rpow (by linarith [hx.2]) (by linarith [hx.1]),
      show (1 - x) * (1 + x) = 1 - x ^ 2 by ring]
  have h2 : (1 - X ^ 2) * derivative (derivative (geg lam n)) +
      (C (lam - 1 / 2 - (lam - 1 / 2)) - C (lam - 1 / 2 + (lam - 1 / 2) + 2) * X) *
        derivative (geg lam n) +
          C (n * (n + (lam - 1 / 2) + (lam - 1 / 2) + 1)) * geg lam n = 0 := by
    have e1 : (C (lam - 1 / 2 + (lam - 1 / 2) + 2) : ℝ[X]) = 2 * C lam + 1 := by
      rw [show lam - 1 / 2 + (lam - 1 / 2) + 2 = 2 * lam + 1 by ring, C_add, C_mul, C_1, map_ofNat]
    have e2 : (C (n * (n + (lam - 1 / 2) + (lam - 1 / 2) + 1)) : ℝ[X]) =
        (n : ℝ[X]) * ((n : ℝ[X]) + 2 * C lam) := by
      rw [show (n : ℝ) * (n + (lam - 1 / 2) + (lam - 1 / 2) + 1) = n * (n + 2 * lam) by ring,
        C_mul, C_add, C_mul, map_natCast, map_ofNat]
    rw [e1, e2, sub_self, C_0]
    linear_combination geg_ode lam n
  rw [aeval_of_jacobi_ode hα (jacobi_ode hα hα h1) x, aeval_of_jacobi_ode hα h2 x, hP.2,
    geg_eval_one]

/-! ## The product of two binomial series -/

/-- The binomial series of `(1 - z X)^{-l}` as a formal power series. -/
noncomputable def binomSeries (l z : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => ⟪l⟫_n / n ! * z ^ n

open PowerSeries in
theorem coeff_X_mul_derivative' (f : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative f) =
      n * PowerSeries.coeff n f := by
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

theorem derivative_binomSeries (l z : ℂ) :
    PowerSeries.derivative (binomSeries l z) = PowerSeries.C z * (PowerSeries.C l *
      binomSeries l z + PowerSeries.X * PowerSeries.derivative (binomSeries l z)) := by
  ext n
  rw [PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_C_mul, coeff_X_mul_derivative',
    PowerSeries.coeff_derivative, binomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ascPochhammer_succ_eval, Nat.factorial_succ]
  have h1 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have h2 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast
  field_simp
  ring

/-- The algebra of the next proof. -/
theorem product_ode_algebra {R : Type*} [CommRing R] {A D S L X b₁ b₂ d₁ d₂ : R}
    (e₁ : d₁ = A * (L * b₁ + X * d₁)) (e₂ : d₂ = D * (L * b₂ + X * d₂)) (hS : A + D = S)
    (hP : A * D = 1) :
    (b₁ * d₂ + b₂ * d₁) - S * (X * (b₁ * d₂ + b₂ * d₁)) + X * (X * (b₁ * d₂ + b₂ * d₁)) =
      S * (L * (b₁ * b₂)) - 2 * (L * (X * (b₁ * b₂))) := by
  linear_combination (1 - D * X) * b₂ * e₁ + (1 - A * X) * b₁ * e₂ +
    (X * (b₁ * d₂ + b₂ * d₁) + L * (b₁ * b₂)) * hS -
      (X ^ 2 * (b₁ * d₂ + b₂ * d₁) + 2 * L * X * (b₁ * b₂)) * hP

/-- The coefficients of `(1 - z₁ X)^{-l} (1 - z₂ X)^{-l}` for `z₁ + z₂ = 2 x`, `z₁ z₂ = 1` are the
Gegenbauer polynomials at `x`. -/
theorem coeff_binomSeries_mul (lam : ℝ) {x z₁ z₂ : ℂ} (hs : z₁ + z₂ = 2 * x) (hp : z₁ * z₂ = 1)
    (n : ℕ) : PowerSeries.coeff n (binomSeries lam z₁ * binomSeries lam z₂) =
      aeval x (geg lam n) := by
  set G := binomSeries lam z₁ * binomSeries lam z₂ with hG
  have hode : PowerSeries.derivative G -
      PowerSeries.C (2 * x) * (PowerSeries.X * PowerSeries.derivative G) +
        PowerSeries.X * (PowerSeries.X * PowerSeries.derivative G) =
      PowerSeries.C (2 * x) * (PowerSeries.C (lam : ℂ) * G) -
        2 * (PowerSeries.C (lam : ℂ) * (PowerSeries.X * G)) := by
    rw [hG, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine product_ode_algebra (derivative_binomSeries _ z₁) (derivative_binomSeries _ z₂) ?_ ?_
    · rw [← hs, map_add]
    · rw [← map_mul, hp, map_one]
  have h0 : PowerSeries.coeff 0 G = 1 := by
    rw [hG, PowerSeries.coeff_mul]
    simp [binomSeries]
  have h1 : PowerSeries.coeff 1 G = 2 * lam * x := by
    have h := congrArg (PowerSeries.coeff 0) hode
    rw [map_add, map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_derivative, h0, two_mul (PowerSeries.C (lam : ℂ) * _), map_add,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, Nat.cast_zero, zero_add] at h
    linear_combination h
  have h2 (n : ℕ) : ((n : ℂ) + 2) * PowerSeries.coeff (n + 2) G =
      2 * ((n : ℂ) + 1 + lam) * x * PowerSeries.coeff (n + 1) G -
        ((n : ℂ) + 2 * lam) * PowerSeries.coeff n G := by
    have h := congrArg (PowerSeries.coeff (n + 1)) hode
    rw [map_add, map_sub, map_sub, PowerSeries.coeff_C_mul, coeff_X_mul_derivative',
      PowerSeries.coeff_succ_X_mul, coeff_X_mul_derivative', PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative,
      two_mul (PowerSeries.C (lam : ℂ) * _), map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul] at h
    push_cast at h
    linear_combination h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [h0, geg, map_one]
    | 1 => rw [h1, geg, map_mul, map_mul, aeval_C, aeval_X, map_ofNat, Complex.coe_algebraMap]
    | n + 2 =>
      have h3 := congrArg (aeval x) (geg_rec lam n)
      simp only [map_mul, map_sub, map_add, map_natCast, map_ofNat, map_one, aeval_C, aeval_X,
        Complex.coe_algebraMap] at h3
      have h4 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by lia : n + 2 ≠ 0)
      refine mul_left_cancel₀ h4 ?_
      rw [h2 n, h3, ih (n + 1) (by lia), ih n (by lia)]

/-- The terms of the product of the two binomial series. -/
private noncomputable def binomTerm (l z r : ℂ) (n : ℕ) : ℂ := ⟪l⟫_n / n ! * (r * z) ^ n

private theorem binomTerm_mul (l z₁ z₂ r : ℂ) (i j : ℕ) :
    binomTerm l z₁ r i * binomTerm l z₂ r j =
      PowerSeries.coeff i (binomSeries l z₁) * PowerSeries.coeff j (binomSeries l z₂) *
        r ^ (i + j) := by
  rw [binomTerm, binomTerm, binomSeries, binomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    pow_add, mul_pow, mul_pow]
  generalize ⟪l⟫_i / (i ! : ℂ) = a
  generalize ⟪l⟫_j / (j ! : ℂ) = b
  ring

private theorem sum_binomTerm (lam : ℝ) {x z₁ z₂ : ℂ} (hs : z₁ + z₂ = 2 * x) (hp : z₁ * z₂ = 1)
    (r : ℂ) (n : ℕ) : aeval x (geg lam n) * r ^ n =
      ∑ p ∈ antidiagonal n, binomTerm lam z₁ r p.1 * binomTerm lam z₂ r p.2 := by
  rw [← coeff_binomSeries_mul lam hs hp n, PowerSeries.coeff_mul, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [binomTerm_mul, mem_antidiagonal.1 hp]

private theorem hasSum_binomTerm (l : ℂ) {z r : ℂ} (h : ‖r * z‖ < 1) :
    HasSum (binomTerm l z r) ((1 - r * z) ^ (-l)) :=
  hasSum_one_sub_cpow_neg l h

private theorem hasSum_binomTerm_mul (l : ℂ) {z₁ z₂ r : ℂ} (h1 : ‖r * z₁‖ < 1)
    (h2 : ‖r * z₂‖ < 1) :
    HasSum (fun p : ℕ × ℕ => binomTerm l z₁ r p.1 * binomTerm l z₂ r p.2)
      ((1 - r * z₁) ^ (-l) * (1 - r * z₂) ^ (-l)) := by
  have g1 := hasSum_binomTerm l h1
  have g2 := hasSum_binomTerm l h2
  exact g1.mul g2 (summable_mul_of_summable_norm g1.summable.norm g2.summable.norm)

theorem hasSum_aeval_geg (lam : ℝ) {x z₁ z₂ r : ℂ} (hs : z₁ + z₂ = 2 * x) (hp : z₁ * z₂ = 1)
    (h1 : ‖r * z₁‖ < 1) (h2 : ‖r * z₂‖ < 1) :
    HasSum (fun n => aeval x (geg lam n) * r ^ n)
      ((1 - r * z₁) ^ (-(lam : ℂ)) * (1 - r * z₂) ^ (-(lam : ℂ))) :=
  (hasSum_antidiagonal (hasSum_binomTerm_mul lam h1 h2)).congr_fun
    fun n => sum_binomTerm lam hs hp r n

/-- *Generating functions.* Let `lam > -1/2`, `-1 ≤ x ≤ 1`, and let `r` be complex with `|r| < 1`.
Then `∑_n C_n^{(lam)}(x) r^n = (1 - 2 x r + r^2)^{-lam}`. With `x = cos θ` the right side means
`(1 - r e^{iθ})^{-lam} (1 - r e^{-iθ})^{-lam}` with principal powers. For real `r` it is the usual
power of a positive number. The book has `lam ≠ 0`; for `lam = 0` there are no such polynomials.

Partial: This is part 1 of the theorem. Part 2 is `opol_generating_laguerre`, and part 3 is
`opol_generating_hermite`. -/
@[book "thm:opol-generating"]
theorem opol_generating_gegenbauer {lam : ℝ} (hlam : -(1 / 2) < lam) {P : ℕ → ℝ[X]}
    (hP : ∀ n, IsGegenbauer lam n (P n)) :
    (∀ (θ : ℝ) (r : ℂ), ‖r‖ < 1 →
      HasSum (fun n => (((P n).eval (Real.cos θ) : ℝ) : ℂ) * r ^ n)
        ((1 - r * Complex.exp (θ * Complex.I)) ^ (-(lam : ℂ)) *
          (1 - r * Complex.exp (-(θ * Complex.I))) ^ (-(lam : ℂ)))) ∧
    ∀ x : ℝ, -1 ≤ x → x ≤ 1 → ∀ r : ℝ, |r| < 1 → 0 < 1 - 2 * x * r + r ^ 2 ∧
      HasSum (fun n => (P n).eval x * r ^ n) ((1 - 2 * x * r + r ^ 2) ^ (-lam)) := by
  have key (θ : ℝ) (r : ℂ) (hr : ‖r‖ < 1) :
      HasSum (fun n => (((P n).eval (Real.cos θ) : ℝ) : ℂ) * r ^ n)
        ((1 - r * Complex.exp (θ * Complex.I)) ^ (-(lam : ℂ)) *
          (1 - r * Complex.exp (-(θ * Complex.I))) ^ (-(lam : ℂ))) := by
    have hs : Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I)) =
        2 * (Real.cos θ : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos, neg_mul]
      ring
    have hp : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h1 : ‖r * Complex.exp (θ * Complex.I)‖ < 1 := by
      rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h2 : ‖r * Complex.exp (-(θ * Complex.I))‖ < 1 := by
      rw [← neg_mul, ← Complex.ofReal_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr
    refine (hasSum_aeval_geg lam hs hp h1 h2).congr_fun fun n => ?_
    rw [← (hP n).aeval_eq hlam]
    exact congrArg (· * r ^ n) (aeval_algebraMap_apply_eq_algebraMap_eval (Real.cos θ) (P n)).symm
  refine ⟨key, fun x hx1 hx2 r hr => ?_⟩
  set θ := Real.arccos x with hθ
  have hcos : Real.cos θ = x := Real.cos_arccos hx1 hx2
  have h1 := key θ r (by rwa [Complex.norm_real, Real.norm_eq_abs])
  set w : ℂ := 1 - r * Complex.exp (θ * Complex.I) with hw
  have hre : w.re = 1 - r * x := by
    rw [hw, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      hcos]
  have him : w.im = -(r * Real.sin θ) := by
    rw [hw, Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      zero_sub]
  have hpos : 0 < w.re := by
    have h2 : r * x ≤ |r| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg r) (abs_le.2 ⟨hx1, hx2⟩)
    rw [hre]
    linarith
  have hn : ‖w‖ * ‖w‖ = 1 - 2 * x * r + r ^ 2 := by
    rw [Complex.norm_mul_self_eq_normSq, Complex.normSq_apply, hre, him]
    have h2 := Real.sin_sq_add_cos_sq θ
    rw [hcos] at h2
    linear_combination r ^ 2 * h2
  have hw0 : w ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have harg : w.arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi (Or.inl hpos)
  have hconj : 1 - (r : ℂ) * Complex.exp (-(θ * Complex.I)) = (starRingEnd ℂ) w := by
    rw [hw, map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hval : w ^ (-(lam : ℂ)) * (1 - (r : ℂ) * Complex.exp (-(θ * Complex.I))) ^ (-(lam : ℂ)) =
      (((1 - 2 * x * r + r ^ 2) ^ (-lam) : ℝ) : ℂ) := by
    rw [hconj, Complex.conj_cpow _ _ harg, map_neg, Complex.conj_ofReal, Complex.mul_conj',
      ← Complex.ofReal_neg, Complex.norm_cpow_real, ← hn, Real.mul_rpow hwn.le hwn.le,
      Complex.ofReal_mul, pow_two]
  rw [hval, hcos] at h1
  refine ⟨by rw [← hn]; positivity, Complex.hasSum_ofReal.1 (h1.congr_fun fun n => ?_)⟩
  rw [Complex.ofReal_mul, Complex.ofReal_pow]

end Math3.N23
