/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Math3.N5.Ch10RiemannMapping

/-!
# N5 Chapter 11: Entire Functions

The statements of Chapter 11 of N5 Complex Analysis. Orders and exponents of convergence take
values in `ℝ≥0∞`, so that a function or a sequence with no finite bound has the value `∞`.

These statements are not stated here: the convergence of absolutely convergent products
`thm:ent-product-convergence`, products of holomorphic functions `thm:ent-product-holomorphic`,
the locally uniform convergence in `prop:ent-cotangent` and `thm:ent-sine-product`, the bound
for the elementary factors `prop:ent-elementary-bound`, the factorization theorems of Weierstrass
`thm:ent-weierstrass` and Hadamard `thm:ent-hadamard`, the Mittag-Leffler theorem
`thm:ent-mittag-leffler`, `thm:ent-quotient`, `prop:ent-order-examples`,
`prop:ent-zero-count`, `cor:ent-noninteger-order`, `cor:ent-finite-blaschke` and the Blaschke
condition `thm:ent-blaschke-condition`.
-/

namespace Math3.N5

open Set Filter Topology Metric MeromorphicOn ComplexConjugate
open scoped ENNReal NNReal

/-! ### Infinite products -/

/-- The product `∏ p n` converges with the value `P` when only finitely many `p n` are `0`, and
for some `n₀` beyond the last zero factor the partial products `∏_{n₀ ≤ n < N} p n` tend to a
limit `Q ≠ 0`. Then `P = p 0 ⋯ p (n₀ - 1) · Q`. Mathlib's `HasProd` is a different notion, with
unordered products and with no condition on the limit. -/
@[book "def:ent-infinite-product"]
def HasInfiniteProdBook (p : ℕ → ℂ) (P : ℂ) : Prop :=
  ∃ n₀ : ℕ, (∀ n, n₀ ≤ n → p n ≠ 0) ∧ ∃ Q : ℂ, Q ≠ 0 ∧
    Tendsto (fun N => ∏ n ∈ Finset.Ico n₀ N, p n) atTop (𝓝 Q) ∧
      P = (∏ n ∈ Finset.range n₀, p n) * Q

/-- **Proposition (partial fractions of the cotangent).** For `z ∈ ℂ \ ℤ`,
`π cot πz = 1/z + ∑_{n ≥ 1} (1/(z - n) + 1/(z + n))`.

In Lean: Mathlib's `cot_series_rep`. The sum of the two terms for `n` is `2z/(z² - n²)`. -/
@[book "prop:ent-cotangent"]
theorem cotangent_partial_fractions {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Real.pi * Complex.cot (Real.pi * z) = 1 / z + ∑' n : ℕ+, (1 / (z - n) + 1 / (z + n)) :=
  cot_series_rep hz

/-- **Theorem (the sine product).** For all `z ∈ ℂ`, the partial products
`πz ∏_{n=1}^{N} (1 - z²/n²)` tend to `sin πz`.

In Lean: Mathlib's `Complex.tendsto_euler_sin_prod`. The locally uniform convergence is not
stated here. -/
@[book "thm:ent-sine-product"]
theorem sine_product (z : ℂ) :
    Tendsto (fun N : ℕ => Real.pi * z * ∏ j ∈ Finset.range N, (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      atTop (𝓝 (Complex.sin (Real.pi * z))) :=
  Complex.tendsto_euler_sin_prod z

/-! ### Weierstrass factorization -/

/-- The elementary factor `E_p(w) = (1 - w) exp(w + w²/2 + ⋯ + w^p/p)`, with `E_0(w) = 1 - w`. -/
@[book "def:ent-elementary-factor"]
noncomputable def elementaryFactorBook (p : ℕ) (w : ℂ) : ℂ :=
  (1 - w) * Complex.exp (∑ k ∈ Finset.Icc 1 p, w ^ k / k)

/-- **Theorem (Jensen's formula).** Let `f` be analytic on a neighbourhood of the closed disc
`D̄(c, |R|)`, with `f(c) ≠ 0`. Then the circle average of `log |f|` over `C(c, R)` is
`log |f(c)| + ∑ ord_u(f) log (R/|c - u|)`, with the sum over the zeros `u` in the disc.

In Lean: Mathlib's `AnalyticOnNhd.circleAverage_log_norm`, with the orders of the zeros given by
`MeromorphicOn.divisor`. Mathlib does not need the condition that `f` has no zeros on the
circle. -/
@[book "thm:ent-jensen"]
theorem jensen_formula {c : ℂ} {R : ℝ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall c |R|))
    (h₀ : f c ≠ 0) :
    Real.circleAverage (fun z => Real.log ‖f z‖) c R =
      ∑ᶠ u, divisor f (closedBall c |R|) u * Real.log (R * ‖c - u‖⁻¹) + Real.log ‖f c‖ :=
  hf.circleAverage_log_norm h₀

/-! ### The order of an entire function -/

/-- The order of an entire function `f`: the lower bound of the `λ ≥ 0` with
`|f(z)| ≤ exp(r^λ)` for `|z| ≤ r` and all large `r`. It is `∞` when there is no such `λ`. -/
@[book "def:ent-order"]
noncomputable def entireOrderBook (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨅ (l : ℝ≥0) (_ : ∀ᶠ r in atTop, ∀ z : ℂ, ‖z‖ ≤ r → ‖f z‖ ≤ Real.exp (r ^ (l : ℝ))), (l : ℝ≥0∞)

/-- The exponent of convergence of a sequence `a` of nonzero numbers with `|a n| → ∞`: the lower
bound of the `s > 0` with `∑ |a n|^(-s) < ∞`, and `∞` when there is no such `s`. -/
@[book "def:ent-exponent-convergence"]
noncomputable def exponentOfConvergenceBook (a : ℕ → ℂ) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : 0 < s ∧ Summable fun n => ‖a n‖ ^ (-(s : ℝ))), (s : ℝ≥0∞)

/-- The genus of a sequence `a` with a finite exponent of convergence: the least `p ≥ 0` with
`∑ |a n|^(-(p + 1)) < ∞`. -/
@[book "def:ent-genus"]
noncomputable def genusBook (a : ℕ → ℂ) : ℕ :=
  sInf {p : ℕ | Summable fun n => ‖a n‖ ^ (-((p : ℝ) + 1))}

/-! ### Blaschke products -/

/-- The finite Blaschke product `B(z) = e^{iθ} ∏_k (z - a_k)/(1 - ā_k z)` with the zeros
`a_1, …, a_n` in the unit disc. -/
@[book "def:ent-blaschke"]
noncomputable def finiteBlaschkeBook {n : ℕ} (θ : ℝ) (a : Fin n → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (θ * Complex.I) * ∏ k, (z - a k) / (1 - conj (a k) * z)

end Math3.N5
