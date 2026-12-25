/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Order.Filter.AtTopBot.Interval
import Math3.N8.Ch01FourierSeries

/-!
# N8 Chapter 3: The L² theory

The statements of Chapter 3 of N8 Fourier Analysis. The space `L²(𝕋)` is Mathlib's
`Lp ℂ 2 haarAddCircle` on `AddCircle (2 * π)`, with the inner product
`⟪f, g⟫ = 1 / 2π ∫ conj f g`, and `ℓ²(ℤ)` is Mathlib's `ℓ²(ℤ, ℂ)`. The functions `e_n` are
Mathlib's `fourierLp 2 n`, and they form the Hilbert basis `fourierBasis`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N8

open AddCircle Complex MeasureTheory Filter Topology Set
open scoped Real ComplexConjugate ComplexOrder lp

attribute [local instance] fact_two_pi_pos

local notation "𝕋" => AddCircle (2 * π)

/-! ### Parseval and Riesz-Fischer -/

/-- Parseval's identity `‖f‖₂² = ∑ |f̂(n)|²` for `f ∈ L²(𝕋)`, and the completeness of the system
`(e_n)`: a function of `L²(𝕋)` with all coefficients `0` is `0`.

Partial: Part 1, the bound of `‖f - S_N f‖₂` by the Fejér means and the limits `0`, is left out. -/
@[book "thm:ltwo-parseval-fejer"]
theorem ltwo_parseval_fejer (f : Lp ℂ 2 (haarAddCircle (T := 2 * π))) :
    ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂haarAddCircle ∧
    ((∀ n, fourierCoeff f n = 0) → f = 0) := by
  refine ⟨tsum_sq_fourierCoeff f, fun h => ?_⟩
  apply fourierBasis.repr.injective
  rw [map_zero]
  refine lp.ext (funext fun n => ?_)
  rw [fourierBasis_repr, h]
  rfl

/-- Parseval's identity for inner products:
`1 / 2π ∫ conj f g = ∑ conj (f̂(n)) ĝ(n)` for `f, g ∈ L²(𝕋)`.

Partial: The bound `∑ |f̂(n)| |ĝ(n)| ≤ ‖f‖₂ ‖g‖₂` is left out. -/
@[book "prop:ltwo-polarized"]
theorem ltwo_polarized (f g : Lp ℂ 2 (haarAddCircle (T := 2 * π))) :
    HasSum (fun n : ℤ => conj (fourierCoeff f n) * fourierCoeff g n)
      (∫ t, conj (f t) * g t ∂haarAddCircle) := by
  have h := fourierBasis.hasSum_inner_mul_inner f g
  convert h using 1
  · ext n
    rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply,
      fourierBasis_repr, fourierBasis_repr]
  · rw [MeasureTheory.L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp [mul_comm])

/-- The Riesz-Fischer theorem: `f ↦ f̂` is a unitary isomorphism of `L²(𝕋)` onto `ℓ²(ℤ)`, so each
`c ∈ ℓ²(ℤ)` is `f̂` for exactly one `f`, and the partial sums `∑_{|n| ≤ N} f̂(n) e_n` converge to
`f` in `L²(𝕋)`. -/
@[book "thm:ltwo-riesz-fischer"]
theorem ltwo_riesz_fischer :
    (∃ e : Lp ℂ 2 (haarAddCircle (T := 2 * π)) ≃ₗᵢ[ℂ] ℓ²(ℤ, ℂ),
      ∀ f n, e f n = fourierCoeff f n) ∧
    ∀ f : Lp ℂ 2 (haarAddCircle (T := 2 * π)),
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) N, fourierCoeff f n • fourierLp 2 n)
        atTop (𝓝 f) :=
  ⟨⟨fourierBasis.repr, fun f n => fourierBasis_repr f n⟩,
    fun f => (hasSum_fourier_series_L2 f).comp Finset.tendsto_Icc_neg⟩

/-- The value `ζ(4) = ∑_{n ≥ 1} 1 / n⁴ = π⁴ / 90`. -/
@[book "cor:ltwo-zeta-four"]
theorem ltwo_zeta_four : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 4) (π ^ 4 / 90) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  convert h using 1
  · ext n
    push_cast
    rfl
  · simp

/-! ### Sobolev spaces and positive definite sequences -/

/-- The Sobolev space `H^s(𝕋)`: the `f ∈ L²(𝕋)` with `∑ (1 + n²)^s |f̂(n)|² < ∞`. Its norm is
`ltwoSobolevNorm`. -/
@[book "def:ltwo-sobolev"]
def ltwoSobolev (s : ℝ) : Set (Lp ℂ 2 (haarAddCircle (T := 2 * π))) :=
  {f | Summable fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeff f n‖ ^ 2}

/-- The norm `‖f‖_{H^s} = (∑ (1 + n²)^s |f̂(n)|²)^{1/2}`. -/
noncomputable def ltwoSobolevNorm (s : ℝ) (f : Lp ℂ 2 (haarAddCircle (T := 2 * π))) : ℝ :=
  √(∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeff f n‖ ^ 2)

/-- A sequence `(c_n)_{n ∈ ℤ}` is positive definite if `∑_{j,k ≤ N} c_{j-k} z_j conj z_k ≥ 0` for
all `N` and all `z_0, …, z_N`. -/
@[book "def:ltwo-positive-definite"]
def LtwoPositiveDefinite (c : ℤ → ℂ) : Prop :=
  ∀ (N : ℕ) (z : ℕ → ℂ), 0 ≤ ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
    c ((j : ℤ) - k) * z j * conj (z k)

/-! ### Bernoulli polynomials -/

/-- The Fourier series of the Bernoulli polynomials, in the variable `x = θ / 2π` of `[0, 1]`.
The coefficients of `B_k` on `[0, 1]` are `0` at `n = 0` and `-k! / (2πin)^k` at `n ≠ 0`, and for
`k ≥ 2` and `0 ≤ x ≤ 1`, `B_k(x) = -k! / (2πi)^k ∑_{n ≠ 0} e^{2πinx} / n^k`. In Lean the term of
`n = 0` is `1 / 0 = 0`, and the sum is written as `∑ e^{2πinx} / n^k = -(2πi)^k / k! B_k(x)`.

Partial: The uniform convergence of the series is left out. -/
@[book "prop:ltwo-bernoulli"]
theorem ltwo_bernoulli {k : ℕ} (hk : k ≠ 0) :
    fourierCoeffOn zero_lt_one (fun x => (bernoulliFun k x : ℂ)) 0 = 0 ∧
    (∀ n : ℤ, n ≠ 0 →
      fourierCoeffOn zero_lt_one (fun x => (bernoulliFun k x : ℂ)) n =
        -k.factorial / (2 * π * I * n) ^ k) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, 2 ≤ k →
      HasSum (fun n : ℤ => 1 / (n : ℂ) ^ k * exp (2 * π * I * n * x))
        (-(2 * π * I) ^ k / k.factorial * bernoulliFun k x) := by
  refine ⟨bernoulliFourierCoeff_zero hk, fun n _ => bernoulliFourierCoeff_eq hk n,
    fun x hx h2 => ?_⟩
  have h := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun h2 hx
  convert h using 1
  ext n
  rw [fourier_coe_apply, ofReal_one, div_one]

end Math3.N8
