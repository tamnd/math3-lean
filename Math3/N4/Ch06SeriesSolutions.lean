/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Math3.Core

/-!
# N4 Chapter 6: Series Solutions

The statements of Chapter 6 of N4 Ordinary Differential Equations. The coefficients `p` and `q` of
an equation `y'' + p(t) y' + q(t) y = 0` are functions `ℝ → ℝ`, and a function is analytic at `t₀`
when it is `AnalyticAt ℝ` there. The Legendre polynomials are real polynomials `ℝ[X]`, and the
Bessel functions use the Gamma function `Real.Gamma`.

These statements are not stated here: the analytic solutions `thm:frob-analytic`, the formula of
Rodrigues `prop:frob-rodrigues`, the theorem of Frobenius `thm:frob-frobenius` and the logarithmic
case `prop:frob-log-case`, the convergence of the Bessel series and the Bessel equation
`thm:frob-bessel-series`, the Bessel functions of order `±1/2` `prop:frob-bessel-half`, and the
recurrences `prop:frob-bessel-recurrence`.
-/

namespace Math3.N4

open Filter Topology Polynomial

/-! ### Ordinary and singular points -/

/-- A point `t₀` is an ordinary point of `y'' + p(t) y' + q(t) y = 0` if `p` and `q` are analytic
at `t₀`. A point that is not ordinary is a singular point. -/
@[book "def:frob-ordinary-point"]
def IsOrdinaryPointBook (p q : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  AnalyticAt ℝ p t₀ ∧ AnalyticAt ℝ q t₀

/-- A singular point `t₀` of `y'' + p(t) y' + q(t) y = 0` is a regular singular point if
`(t - t₀) p(t)` and `(t - t₀)^2 q(t)` are analytic at `t₀`.

In Lean: the book leaves `p` and `q` undefined at `t₀`, and the products are analytic once they get
their limits as values at `t₀`. So we ask for analytic functions `P` and `Q` at `t₀` that agree with
the products near `t₀`, away from `t₀`. -/
@[book "def:frob-regular-singular"]
def IsRegularSingularBook (p q : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ¬IsOrdinaryPointBook p q t₀ ∧ ∃ P Q : ℝ → ℝ, AnalyticAt ℝ P t₀ ∧ AnalyticAt ℝ Q t₀ ∧
    ∀ᶠ t in 𝓝[≠] t₀, (t - t₀) * p t = P t ∧ (t - t₀) ^ 2 * q t = Q t

/-- A singular point that is not regular is an irregular singular point. -/
@[book "def:frob-regular-singular"]
def IsIrregularSingularBook (p q : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ¬IsOrdinaryPointBook p q t₀ ∧ ¬IsRegularSingularBook p q t₀

/-- The quadratic equation `F(r) = r(r - 1) + p₀ r + q₀ = 0`, with `p₀ = p(0)` and `q₀ = q(0)`, is
the indicial equation at `0` of `t^2 y'' + t p(t) y' + q(t) y = 0`. Its roots are the exponents.

In Lean: the polynomial function `F` of the numbers `p₀` and `q₀`. -/
@[book "def:frob-indicial"]
def indicialBook (p₀ q₀ r : ℝ) : ℝ :=
  r * (r - 1) + p₀ * r + q₀

/-! ### Legendre polynomials -/

/-- For `n = 0, 1, 2, …` the Legendre polynomial `P_n` is the polynomial solution of Legendre's
equation `(1 - t^2) y'' - 2t y' + λ y = 0` with `λ = n(n + 1)` and `P_n(1) = 1`.

In Lean: the property of a polynomial `P` to solve the equation as an identity of polynomials and
to have `P(1) = 1`. -/
@[book "def:frob-legendre-poly"]
def IsLegendrePolyBook (n : ℕ) (P : ℝ[X]) : Prop :=
  (1 - X ^ 2) * derivative (derivative P) - 2 * X * derivative P + C ((n : ℝ) * (n + 1)) * P = 0 ∧
    P.eval 1 = 1

/-- For `m ≠ n`, `∫_{-1}^1 P_m(t) P_n(t) dt = 0`.

In Lean: the proof uses only the equations of `P_m` and `P_n`. The function
`F = (1 - t^2)(P_n P_m' - P_m P_n')` has the derivative `(n(n + 1) - m(m + 1)) P_m P_n` and
vanishes at `±1`. -/
@[book "thm:frob-legendre-orthogonal"]
theorem legendre_orthogonal_book {m n : ℕ} {Pm Pn : ℝ[X]} (hm : IsLegendrePolyBook m Pm)
    (hn : IsLegendrePolyBook n Pn) (hmn : m ≠ n) :
    ∫ t in (-1 : ℝ)..1, Pm.eval t * Pn.eval t = 0 := by
  have hab : (n : ℝ) * (n + 1) - m * (m + 1) ≠ 0 := by
    intro h
    have h' : ((n : ℝ) - m) * (n + m + 1) = 0 := by linear_combination h
    have hpos : (0 : ℝ) < n + m + 1 := by positivity
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact hmn (by exact_mod_cast (by linarith : (m : ℝ) = n))
    · linarith
  have em := fun t : ℝ => congrArg (eval t) hm.1
  have en := fun t : ℝ => congrArg (eval t) hn.1
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat,
    eval_zero] at em en
  have hF : ∀ t, HasDerivAt
      (fun t => (1 - t * t) * (Pn.eval t * (derivative Pm).eval t -
        Pm.eval t * (derivative Pn).eval t))
      (((n : ℝ) * (n + 1) - m * (m + 1)) * (Pm.eval t * Pn.eval t)) t := by
    intro t
    have h := (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_sub 1).mul
      (((Pn.hasDerivAt t).mul ((derivative Pm).hasDerivAt t)).sub
        ((Pm.hasDerivAt t).mul ((derivative Pn).hasDerivAt t)))
    convert h using 1
    simp only [Pi.mul_apply, Pi.sub_apply]
    linear_combination Pm.eval t * en t - Pn.eval t * em t
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (fun t _ => hF t)
    ((((Polynomial.continuous Pm).mul (Polynomial.continuous Pn)).const_mul _).intervalIntegrable
      _ _)
  rw [intervalIntegral.integral_const_mul] at hint
  have h0 : ((n : ℝ) * (n + 1) - m * (m + 1)) * ∫ t in (-1 : ℝ)..1, Pm.eval t * Pn.eval t = 0 := by
    rw [hint]
    ring
  exact (mul_eq_zero.1 h0).resolve_left hab

/-! ### Bessel functions -/

/-- For real `ν` the Bessel function of the first kind of order `ν` is
`J_ν(x) = ∑_{m ≥ 0} (-1)^m / (m! Γ(m + ν + 1)) (x/2)^{2m + ν}` for `x > 0`, where
`1/Γ(m + ν + 1)` is read as `0` when `m + ν + 1` is `0` or a negative integer.

In Lean: the sum is `tsum`. `Real.Gamma` is `0` at `0` and at the negative integers, and a division
by `0` gives `0`, so the terms with `m + ν + 1` a pole of `Γ` are `0`, as in the book. -/
@[book "def:frob-bessel"]
noncomputable def besselJBook (ν x : ℝ) : ℝ :=
  ∑' m : ℕ, (-1) ^ m / (m.factorial * Real.Gamma (m + ν + 1)) * (x / 2) ^ (2 * m + ν)

end Math3.N4
