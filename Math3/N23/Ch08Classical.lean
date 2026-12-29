/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Math3.N23.Ch07Sums
import Math3.N23.Ch08Orthogonal
import Math3.Core

/-!
# N23 Chapter 8: The differential equations of the classical polynomials

The equations of order two of the Jacobi, Laguerre and Hermite polynomials from Chapter 8 of N23
Special Functions, Asymptotics and Approximation, the formula of the Jacobi polynomials with the
hypergeometric function, and the coefficients of the Laguerre polynomials.

The three equations have one proof for a `PearsonWeight`. The operator
`D y = φ y'' + (ψ + φ') y'` is symmetric for the weight, and it does not raise the degree.
-/

namespace Math3.N23

open MeasureTheory Polynomial Set
open scoped Nat

/-! ## The operator of a weight -/

theorem coeff_X_mul_derivative (p : ℝ[X]) (k : ℕ) : (X * derivative p).coeff k = k * p.coeff k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

namespace PearsonWeight

variable (W : PearsonWeight)

/-- The operator `D y = φ y'' + (ψ + φ') y'`, which is `(w φ y')' / w`. -/
noncomputable def op (y : ℝ[X]) : ℝ[X] :=
  W.φ * derivative (derivative y) + (W.ψ + derivative W.φ) * derivative y

theorem int_op_mul (y q : ℝ[X]) :
    W.int (W.op y * q) = -W.int (W.φ * (derivative y * derivative q)) := by
  have h : W.int ((W.ψ + derivative W.φ) * (derivative y * q) +
      W.φ * derivative (derivative y * q)) = 0 := W.boundary _
  have h1 : (W.ψ + derivative W.φ) * (derivative y * q) + W.φ * derivative (derivative y * q) =
      W.op y * q + W.φ * (derivative y * derivative q) := by
    rw [op, derivative_mul]
    ring
  rw [h1, W.int_add] at h
  linarith

theorem int_op_symm (y q : ℝ[X]) : W.int (W.op y * q) = W.int (W.op q * y) := by
  rw [int_op_mul, int_op_mul, mul_comm (derivative y)]

theorem coeff_op (y : ℝ[X]) (k : ℕ) :
    (W.op y).coeff k =
      (k * (k - 1) * W.φ.coeff 2 + k * (W.ψ.coeff 1 + 2 * W.φ.coeff 2)) * y.coeff k +
        (k * W.φ.coeff 1 + (W.ψ.coeff 0 + W.φ.coeff 1)) * (y.coeff (k + 1) * (k + 1)) +
          W.φ.coeff 0 * (y.coeff (k + 1 + 1) * (k + 1 + 1) * (k + 1)) := by
  have hφ : W.φ = C (W.φ.coeff 2) * X ^ 2 + C (W.φ.coeff 1) * X + C (W.φ.coeff 0) :=
    eq_quadratic_of_degree_le_two (natDegree_le_iff_degree_le.1 W.natDegree_φ)
  have hψ : W.ψ = C (W.ψ.coeff 1) * X + C (W.ψ.coeff 0) :=
    eq_X_add_C_of_natDegree_le_one W.natDegree_ψ
  generalize W.φ.coeff 2 = a at *
  generalize W.φ.coeff 1 = b at *
  generalize W.φ.coeff 0 = c at *
  generalize W.ψ.coeff 1 = p at *
  generalize W.ψ.coeff 0 = q at *
  have hφ' : derivative W.φ = C (2 * a) * X + C b := by
    rw [hφ, derivative_add, derivative_add, derivative_C_mul, derivative_X_sq, derivative_C_mul,
      derivative_X, derivative_C, C_mul]
    ring
  have h : W.op y = C a * (X * derivative (X * derivative y) - X * derivative y) +
      C b * (X * derivative (derivative y)) + C c * derivative (derivative y) +
        C (p + 2 * a) * (X * derivative y) + C (q + b) * derivative y := by
    rw [op, hφ', hψ, hφ, derivative_mul, derivative_X, C_add, C_add]
    ring
  rw [h]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul_derivative, coeff_derivative]
  push_cast
  ring

/-- The polynomial of degree `n` that is orthogonal to all polynomials of lower degree is an
eigenfunction of the operator. -/
theorem op_eq {n : ℕ} {P : ℝ[X]} (hP : IsOrthogonalOfDegree W.S W.w n P) :
    W.op P = C (n * (n - 1) * W.φ.coeff 2 + n * (W.ψ.coeff 1 + 2 * W.φ.coeff 2)) * P := by
  set ν : ℝ := n * (n - 1) * W.φ.coeff 2 + n * (W.ψ.coeff 1 + 2 * W.φ.coeff 2) with hν
  have hP0 : ∀ m : ℕ, n < m → P.coeff m = 0 := fun m hm =>
    coeff_eq_zero_of_natDegree_lt (by rw [hP.1]; exact hm)
  have horth (q : ℝ[X]) (hq : q.degree < n) : W.int (q * P) = 0 := by
    rw [W.int_eq_orthogonal]
    exact hP.2 q hq
  set E := W.op P - C ν * P with hE
  have hE0 : ∀ m : ℕ, n ≤ m → E.coeff m = 0 := by
    intro m hm
    rw [hE, coeff_sub, coeff_C_mul, coeff_op, hP0 (m + 1) (by lia), hP0 (m + 1 + 1) (by lia)]
    rcases hm.eq_or_lt with rfl | hm
    · rw [← hν]
      ring
    · rw [hP0 m hm]
      ring
  have hE1 : E.degree < n := (degree_lt_iff_coeff_zero _ _).2 hE0
  have hE2 : (W.op E).degree < n := (degree_lt_iff_coeff_zero _ _).2 fun m hm => by
    rw [coeff_op, hE0 m hm, hE0 (m + 1) (by lia), hE0 (m + 1 + 1) (by lia)]
    ring
  have hEE : W.int (E * E) = 0 := by
    have h1 : E * E = W.op P * E + C (-ν) * (E * P) := by
      conv_lhs => rw [hE, sub_mul]
      rw [C_neg]
      ring
    rw [h1, W.int_add, W.int_C_mul, W.int_op_symm, horth _ hE2, horth _ hE1, mul_zero, add_zero]
  exact sub_eq_zero.1 (W.eq_zero_of_int_mul_self hEE)

end PearsonWeight

/-! ## The three equations -/

theorem jacobi_ode {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} {P : ℝ[X]}
    (hP : IsOrthogonalOfDegree (jacobiWeight hα hβ).S (jacobiWeight hα hβ).w n P) :
    (1 - X ^ 2) * derivative (derivative P) + (C (β - α) - C (α + β + 2) * X) * derivative P +
      C (n * (n + α + β + 1)) * P = 0 := by
  have h : (1 - X ^ 2) * derivative (derivative P) +
      ((C (β - α) - C (α + β) * X) + derivative (1 - X ^ 2 : ℝ[X])) * derivative P =
        C (n * (n - 1) * (1 - X ^ 2 : ℝ[X]).coeff 2 +
          n * ((C (β - α) - C (α + β) * X : ℝ[X]).coeff 1 + 2 * (1 - X ^ 2 : ℝ[X]).coeff 2)) *
            P := (jacobiWeight hα hβ).op_eq hP
  have e1 : (1 - X ^ 2 : ℝ[X]).coeff 2 = -1 := by simp [coeff_one]
  have e2 : (C (β - α) - C (α + β) * X : ℝ[X]).coeff 1 = -(α + β) := by simp [coeff_C]
  have e3 : derivative (1 - X ^ 2 : ℝ[X]) = -(C 2 * X) := by
    rw [derivative_sub, derivative_one, derivative_X_sq, zero_sub]
  have e4 : ((n : ℝ) * (n - 1) * -1 + n * (-(α + β) + 2 * -1)) = -(n * (n + α + β + 1)) := by ring
  rw [e1, e2, e3, e4, C_neg] at h
  rw [C_add (a := α + β)]
  linear_combination h

theorem laguerre_ode {α : ℝ} (hα : -1 < α) {n : ℕ} {P : ℝ[X]} (hP : IsLaguerre α n P) :
    X * derivative (derivative P) + (C (α + 1) - X) * derivative P + C (n : ℝ) * P = 0 := by
  have h : X * derivative (derivative P) + ((C α - C 1 * X) + derivative (X : ℝ[X])) *
      derivative P = C (n * (n - 1) * (X : ℝ[X]).coeff 2 +
        n * ((C α - C 1 * X : ℝ[X]).coeff 1 + 2 * (X : ℝ[X]).coeff 2)) * P :=
    (laguerreWeight hα).op_eq hP.1
  have e1 : (X : ℝ[X]).coeff 2 = 0 := by simp [coeff_X]
  have e2 : (C α - C 1 * X : ℝ[X]).coeff 1 = -1 := by simp
  have e4 : ((n : ℝ) * (n - 1) * 0 + n * (-1 + 2 * 0)) = -(n : ℝ) := by ring
  rw [e1, e2, e4, derivative_X, C_neg, C_1] at h
  rw [C_add, C_1]
  linear_combination h

theorem hermite_ode {n : ℕ} {P : ℝ[X]} (hP : IsHermite n P) :
    derivative (derivative P) - C 2 * X * derivative P + C (2 * n : ℝ) * P = 0 := by
  have h : 1 * derivative (derivative P) + ((C 0 - C 2 * X) + derivative (1 : ℝ[X])) *
      derivative P = C (n * (n - 1) * (1 : ℝ[X]).coeff 2 +
        n * ((C 0 - C 2 * X : ℝ[X]).coeff 1 + 2 * (1 : ℝ[X]).coeff 2)) * P :=
    hermiteWeight.op_eq hP.1
  have e1 : (1 : ℝ[X]).coeff 2 = 0 := by simp [coeff_one]
  have e2 : (C 0 - C 2 * X : ℝ[X]).coeff 1 = -2 := by simp [coeff_C]
  have e4 : ((n : ℝ) * (n - 1) * 0 + n * (-2 + 2 * 0)) = -(2 * n : ℝ) := by ring
  rw [e1, e2, e4, derivative_one, C_neg, C_0] at h
  linear_combination h

/-! ## Polynomial solutions of the hypergeometric equation -/

/-- The value of a polynomial as a sum over all exponents. -/
theorem hasSum_coeff_mul_pow (U : ℝ[X]) (z : ℂ) :
    HasSum (fun k => (U.coeff k : ℂ) * z ^ k) (aeval z U) := by
  have h1 : aeval z U = ∑ k ∈ Finset.range (U.natDegree + 1), (U.coeff k : ℂ) * z ^ k := by
    rw [aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.real_smul]
  rw [h1]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [coeff_eq_zero_of_natDegree_lt (by lia), Complex.ofReal_zero, zero_mul]

/-- A polynomial solution of the hypergeometric equation is a multiple of `F(a, b; c; z)`. -/
theorem aeval_eq_hypergeometric {a b c : ℝ} (hc : ∀ k : ℕ, c ≠ -k) {U : ℝ[X]}
    (h : X * (1 - X) * derivative (derivative U) + (C c - C (a + b + 1) * X) * derivative U -
      C (a * b) * U = 0) (z : ℂ) :
    aeval z U = U.coeff 0 * hypergeometric a b c z := by
  have hc' : ∀ k : ℕ, (c : ℂ) ≠ -k := fun k hk => hc k (by exact_mod_cast hk)
  have h1 : X * derivative (derivative U) -
      (X * derivative (X * derivative U) - X * derivative U) + C c * derivative U -
        C (a + b + 1) * (X * derivative U) - C (a * b) * U = 0 := by
    rw [← h, derivative_mul, derivative_X]
    ring
  have h2 (k : ℕ) : ((k : ℝ) + 1) * (c + k) * U.coeff (k + 1) = (a + k) * (b + k) * U.coeff k := by
    have h3 := congrArg (fun p : ℝ[X] => p.coeff k) h1
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul_derivative, coeff_derivative,
      coeff_zero] at h3
    linear_combination h3
  have h4 (k : ℕ) : (U.coeff k : ℂ) = U.coeff 0 * hygfCoeff a b c k := by
    induction k with
    | zero => rw [hygfCoeff_zero, mul_one]
    | succ k ih =>
      have h5 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
      have h6 := add_natCast_ne_zero_of_forall hc' k
      have h7 := succ_mul_hygfCoeff_succ (a : ℂ) b hc' k
      have h8 : ((k : ℂ) + 1) * (c + k) * U.coeff (k + 1) = (a + k) * (b + k) * U.coeff k := by
        exact_mod_cast h2 k
      rw [div_mul_eq_mul_div, eq_div_iff h6] at h7
      refine mul_left_cancel₀ (mul_ne_zero h5 h6) ?_
      rw [h8, ih]
      linear_combination -(U.coeff 0 : ℂ) * h7
  rw [hypergeometric_eq_tsum_coeff, ← tsum_mul_left, ← (hasSum_coeff_mul_pow U z).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [h4 k, mul_assoc]

/-- A polynomial solution of the equation of the Jacobi polynomials is known from its value at
`1`. -/
theorem aeval_of_jacobi_ode {α β : ℝ} (hα : -1 < α) {n : ℕ} {P : ℝ[X]}
    (h : (1 - X ^ 2) * derivative (derivative P) +
      (C (β - α) - C (α + β + 2) * X) * derivative P + C (n * (n + α + β + 1)) * P = 0) (x : ℂ) :
    aeval x P = (P.eval 1 : ℝ) *
      hypergeometric (-n) (n + α + β + 1) (α + 1) ((1 - x) / 2) := by
  set q : ℝ[X] := 1 - C 2 * X with hq
  have hq' : derivative q = -C 2 := by
    rw [hq, derivative_sub, derivative_one, derivative_C_mul, derivative_X, mul_one, zero_sub]
  have h1 : derivative (P.comp q) = -(C 2 * (derivative P).comp q) := by
    rw [derivative_comp, hq', neg_mul]
  have h2 : derivative (derivative (P.comp q)) =
      C 2 * (C 2 * (derivative (derivative P)).comp q) := by
    rw [h1, derivative_neg, derivative_C_mul, derivative_comp, hq']
    ring
  have h3 := congrArg (fun p : ℝ[X] => p.comp q) h
  simp only [add_comp, sub_comp, mul_comp, one_comp, pow_comp, X_comp, C_comp, zero_comp] at h3
  have hode : X * (1 - X) * derivative (derivative (P.comp q)) +
      (C (α + 1) - C (-(n : ℝ) + (n + α + β + 1) + 1) * X) * derivative (P.comp q) -
        C (-(n : ℝ) * (n + α + β + 1)) * P.comp q = 0 := by
    have e1 : (C (-(n : ℝ) + (n + α + β + 1) + 1) : ℝ[X]) = C (α + β + 2) :=
      congrArg C (by ring)
    have e2 : (C (-(n : ℝ) * (n + α + β + 1)) : ℝ[X]) = -C (n * (n + α + β + 1)) := by
      rw [← C_neg]
      exact congrArg C (by ring)
    have e3 : (C (β - α) : ℝ[X]) = C (α + β + 2) - C 2 * C (α + 1) := by
      rw [← C_mul, ← C_sub]
      exact congrArg C (by ring)
    have e4 : (C 2 : ℝ[X]) = 2 := map_ofNat C 2
    rw [h2, h1, e1, e2]
    rw [e3, hq, e4] at h3
    rw [hq, e4]
    linear_combination h3
  have h5 := aeval_eq_hypergeometric (fun k hk => by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith) hode ((1 - x) / 2)
  have h6 : aeval ((1 - x) / 2) q = x := by
    rw [hq, map_sub, map_one, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap,
      Complex.ofReal_ofNat]
    ring
  have h7 : (P.comp q).coeff 0 = P.eval 1 := by
    rw [coeff_zero_eq_eval_zero, eval_comp, hq]
    simp
  rw [aeval_comp, h6, h7] at h5
  rw [h5]
  push_cast
  rfl

/-- 1. The polynomials `y = P_n^{(α, β)}`, `y = L_n^{(α)}` and `y = H_n` satisfy, in this order,
`(1 - x^2) y'' + (β - α - (α + β + 2) x) y' + n (n + α + β + 1) y = 0`,
`x y'' + (α + 1 - x) y' + n y = 0`, and `y'' - 2x y' + 2n y = 0`. The theorem states them as
equations of polynomials.

2. With the hypergeometric function `F`, for all complex `x`,
`P_n^{(α, β)}(x) = (α + 1)_n / n! F(-n, n + α + β + 1; α + 1; (1 - x) / 2)`. -/
@[book "prop:opol-classical-ode"]
theorem opol_classical_ode (n : ℕ) (P : ℝ[X]) :
    (∀ α β : ℝ, -1 < α → -1 < β → IsJacobi α β n P →
      (1 - X ^ 2) * derivative (derivative P) + (C (β - α) - C (α + β + 2) * X) * derivative P +
        C (n * (n + α + β + 1)) * P = 0) ∧
    (∀ α : ℝ, -1 < α → IsLaguerre α n P →
      X * derivative (derivative P) + (C (α + 1) - X) * derivative P + C (n : ℝ) * P = 0) ∧
    (IsHermite n P →
      derivative (derivative P) - C 2 * X * derivative P + C (2 * n : ℝ) * P = 0) ∧
    ∀ α β : ℝ, -1 < α → -1 < β → IsJacobi α β n P → ∀ x : ℂ,
      aeval x P = (ascPochhammer ℂ n).eval ((α : ℂ) + 1) / n ! *
        hypergeometric (-n) (n + α + β + 1) (α + 1) ((1 - x) / 2) := by
  refine ⟨fun α β hα hβ hP => jacobi_ode hα hβ hP.1, fun α hα hP => laguerre_ode hα hP,
    hermite_ode, fun α β hα hβ hP x => ?_⟩
  rw [aeval_of_jacobi_ode hα (jacobi_ode hα hβ hP.1) x, hP.2]
  have h : (((ascPochhammer ℝ n).eval (α + 1) : ℝ) : ℂ) =
      (ascPochhammer ℂ n).eval ((α : ℂ) + 1) := by
    have h1 := eval₂_at_apply (p := ascPochhammer ℝ n) Complex.ofRealHom (α + 1)
    rw [← eval_map, ascPochhammer_map] at h1
    have h2 : Complex.ofRealHom (α + 1) = (α : ℂ) + 1 := by simp
    rw [h2] at h1
    exact h1.symm
  rw [Complex.ofReal_div, h, Complex.ofReal_natCast]

/-! ## The coefficients of the Laguerre polynomials -/

/-- `L_n^{(α)}(x) = ∑_k (-x)^k / k! (α + k + 1)_{n-k} / (n - k)!`. -/
theorem coeff_laguerre {α : ℝ} (hα : -1 < α) {n : ℕ} {P : ℝ[X]} (hP : IsLaguerre α n P) (k : ℕ) :
    ∀ m : ℕ, n = k + m →
      P.coeff k = (-1) ^ k / k ! * ((ascPochhammer ℝ m).eval (α + k + 1) / m !) := by
  have h1 : X * derivative (derivative P) + C (α + 1) * derivative P - X * derivative P +
      C (n : ℝ) * P = 0 := by
    rw [← laguerre_ode hα hP]
    ring
  have h2 (k : ℕ) : ((k : ℝ) + 1) * (α + k + 1) * P.coeff (k + 1) = (k - n) * P.coeff k := by
    have h3 := congrArg (fun p : ℝ[X] => p.coeff k) h1
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul_derivative, coeff_derivative,
      coeff_zero] at h3
    linear_combination h3
  induction k with
  | zero =>
    intro m hm
    rw [zero_add] at hm
    rw [coeff_zero_eq_eval_zero, hP.2, hm, Nat.cast_zero, add_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul]
  | succ k ih =>
    intro m hm
    have h3 := ih (m + 1) (by lia)
    have h4 := h2 k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk' : (0 : ℝ) < α + k + 1 := by
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith
    have hm' : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hkf : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
    have hmf : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
    have e1 : (k : ℝ) - n = -((m : ℝ) + 1) := by
      rw [hm]
      push_cast
      ring
    have e2 : α + ((k + 1 : ℕ) : ℝ) + 1 = α + k + 1 + 1 := by
      push_cast
      ring
    rw [h3, e1, ascPochhammer_eval_succ_left, Nat.factorial_succ] at h4
    refine mul_left_cancel₀ (mul_pos hk hk').ne' ?_
    rw [h4, e2, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp

end Math3.N23
