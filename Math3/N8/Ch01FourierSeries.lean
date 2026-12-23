/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Order.Filter.AtTopBot.Interval
import Math3.Core

/-!
# N8 Chapter 1: Fourier series

The statements of Chapter 1 of N8 Fourier Analysis. The circle `𝕋 = ℝ / 2πℤ` is Mathlib's
`AddCircle (2 * π)` with its Haar measure `haarAddCircle` of total mass one, so that integrals
over `𝕋` are the means `1 / 2π ∫_{-π}^{π}` of the book. The `n`-th Fourier coefficient is
Mathlib's `fourierCoeff f n`, and `fourier n` is the function `θ ↦ e^{inθ}` on `𝕋`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N8

open AddCircle Complex MeasureTheory Filter Topology Set
open scoped Real ComplexConjugate FourierTransform

/-- The length `2π` of the circle is positive. -/
theorem fact_two_pi_pos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

attribute [local instance] fact_two_pi_pos

local notation "𝕋" => AddCircle (2 * π)

/-! ### Fourier coefficients -/

/-- The `n`-th Fourier coefficient of `f`, the mean of `f(θ) e^{-inθ}` over `[-π, π]`.

In Lean: for a function on the circle it is Mathlib's `fourierCoeff f n`, by
`fser_fourier_coefficient_eq`. -/
@[book "def:fser-fourier-coefficient"]
noncomputable def fserFourierCoefficient (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ θ in -π..π, f θ * exp (-(n * θ * I))

/-- The value of `fourier n` at the image of a real number `θ` is `e^{inθ}`. -/
theorem fourier_two_pi_coe (n : ℤ) (θ : ℝ) : fourier n (θ : 𝕋) = exp (n * θ * I) := by
  rw [fourier_coe_apply]
  congr 1
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- The coefficient of the book is Mathlib's `fourierCoeff` of a function on the circle. -/
theorem fser_fourier_coefficient_eq (f : 𝕋 → ℂ) (n : ℤ) :
    fserFourierCoefficient (fun θ : ℝ => f θ) n = fourierCoeff f n := by
  rw [fourierCoeff_eq_intervalIntegral f n (-π), show -π + 2 * π = π by ring,
    fserFourierCoefficient, Complex.real_smul]
  congr 1
  · push_cast
    ring
  · refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [fourier_two_pi_coe, smul_eq_mul]
    rw [mul_comm]
    push_cast
    ring_nf

/-- The Fourier series of `f` is the formal series of the terms `f̂(n) e^{inθ}`, `n ∈ ℤ`.

In Lean: the family of its terms, as continuous functions on the circle. -/
@[book "def:fser-fourier-series"]
noncomputable def fserFourierSeries (f : 𝕋 → ℂ) (n : ℤ) : C(𝕋, ℂ) :=
  fourierCoeff f n • fourier n

/-- The partial sum `S_N f` of order `N` is the sum of the terms of the Fourier series of `f` with
`-N ≤ n ≤ N`. -/
@[book "def:fser-partial-sum"]
noncomputable def fserPartialSum (f : 𝕋 → ℂ) (N : ℕ) : C(𝕋, ℂ) :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, fserFourierSeries f n

/-- The coefficients of a translate, a modulation, the conjugate and the reflection of `f`. -/
@[book "prop:fser-symmetries"]
theorem fser_symmetries (f : 𝕋 → ℂ) (a : ℝ) (k n : ℤ) :
    fourierCoeff (fun θ => f (θ - (a : 𝕋))) n = exp (-(n * a * I)) * fourierCoeff f n ∧
    fourierCoeff (fun θ => fourier k θ * f θ) n = fourierCoeff f (n - k) ∧
    fourierCoeff (fun θ => conj (f θ)) n = conj (fourierCoeff f (-n)) ∧
    fourierCoeff (fun θ => f (-θ)) n = fourierCoeff f (-n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [fourierCoeff]
    rw [← integral_add_right_eq_self (μ := haarAddCircle) _ (a : 𝕋), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [add_sub_cancel_right, smul_eq_mul, fourier_apply, smul_add, toCircle_add]
    have h := fourier_two_pi_coe (-n) a
    rw [fourier_apply] at h
    rw [Circle.coe_mul, h]
    push_cast
    ring_nf
  · simp only [fourierCoeff]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    dsimp only
    rw [show -(n - k) = -n + k by ring, fourier_add, smul_eq_mul, smul_eq_mul]
    ring
  · simp only [fourierCoeff, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp
  · simp only [fourierCoeff]
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp [fourier_apply]

/-- If `f` has a derivative `f'` at every point of `[-π, π]`, with `f'` integrable and
`f(-π) = f(π)`, then `f'` has the coefficients `in f̂(n)`.

Partial: The case of a function that is only piecewise `C¹` is left out. -/
@[book "prop:fser-derivative"]
theorem fser_derivative {f f' : ℝ → ℂ} (hf : ∀ x ∈ uIcc (-π) π, HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume (-π) π) (hper : f (-π) = f π) (n : ℤ) :
    fserFourierCoefficient f' n = n * I * fserFourierCoefficient f n := by
  have hv : ∀ x ∈ uIcc (-π) π, HasDerivAt (fun θ : ℝ => exp (-(n * θ * I)))
      (exp (-(n * x * I)) * (-(n * I))) x := by
    intro x _
    have h1 : HasDerivAt (fun θ : ℝ => -((n : ℂ) * θ * I)) (-(n * I)) x := by
      have h0 : HasDerivAt (fun θ : ℝ => (n : ℂ) * θ * I) (n * I) x := by
        simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (n : ℂ)).mul_const I
      exact h0.neg
    exact h1.cexp
  have hcont : Continuous fun θ : ℝ => exp (-(n * θ * I)) := by fun_prop
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hv hf
    ((hcont.mul continuous_const).intervalIntegrable _ _) hf'
  have hend : exp (-(n * (π : ℝ) * I)) = exp (-(n * ((-π : ℝ) : ℂ) * I)) := by
    have h2 := exp_int_mul_two_pi_mul_I n
    rw [show -(n * ((-π : ℝ) : ℂ) * I) = -(n * (π : ℝ) * I) + (n : ℤ) * (2 * π * I) by
      push_cast; ring, exp_add, h2, mul_one]
  simp only [fserFourierCoefficient]
  have e1 : ∫ θ in -π..π, f' θ * exp (-(n * θ * I)) =
      ∫ θ in -π..π, exp (-(n * θ * I)) * f' θ :=
    intervalIntegral.integral_congr fun θ _ => mul_comm _ _
  have e2 : ∫ θ in -π..π, exp (-(n * θ * I)) * (-(n * I)) * f θ =
      -(n * I) * ∫ θ in -π..π, f θ * exp (-(n * θ * I)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => by ring
  rw [e1, hparts, e2, hend, hper]
  ring

/-! ### Decay and convergence -/

/-- The Riemann-Lebesgue lemma: the Fourier coefficients of an integrable function on the circle
tend to `0` as `|n| → ∞`. In Lean it holds for every function, since the integral of a function
that is not integrable is `0`. -/
@[book "thm:fser-riemann-lebesgue"]
theorem fser_riemann_lebesgue (f : 𝕋 → ℂ) : Tendsto (fourierCoeff f) cofinite (𝓝 0) := by
  set g : ℝ → ℂ := (Ioc (-π) π).indicator fun x => f x
  have key : ∀ n : ℤ, fourierCoeff f n =
      ((2 * π)⁻¹ : ℝ) • ∫ v : ℝ, 𝐞 (-(v * (n / (2 * π)))) • g v := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral f n (-π), show -π + 2 * π = π by ring,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), one_div,
      ← integral_indicator measurableSet_Ioc]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [g, indicator]
    split_ifs
    · rw [Circle.smul_def, smul_eq_mul, smul_eq_mul, fourier_two_pi_coe, Real.fourierChar_apply]
      congr 1
      have : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp
    · simp
  have hcoc : Tendsto (fun n : ℤ => (n : ℝ) / (2 * π)) cofinite (cocompact ℝ) :=
    (Homeomorph.mulRight₀ (2 * π)⁻¹ (by positivity)).isClosedEmbedding.tendsto_cocompact.comp
      Int.tendsto_coe_cofinite
  have := ((Real.tendsto_integral_exp_smul_cocompact g).comp hcoc).const_smul ((2 * π)⁻¹ : ℝ)
  rw [smul_zero] at this
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, key]

/-- If the coefficients of a continuous function `f` on the circle are summable, then the partial
sums `S_N f` converge to `f` uniformly, that is in the sup norm of `C(𝕋, ℂ)`.

Partial: The case of an integrable `f`, with the limit equal to `f` almost everywhere, is left
out. -/
@[book "thm:fser-absolute-convergence"]
theorem fser_absolute_convergence (f : C(𝕋, ℂ)) (h : Summable (fourierCoeff f)) :
    Tendsto (fserPartialSum f) atTop (𝓝 f) :=
  (hasSum_fourier_series_of_summable h).comp Finset.tendsto_Icc_neg

/-! ### Two sums -/

/-- The sums `∑_{k odd} 1 / k² = π² / 8` and `∑_{n ≥ 1} 1 / n² = π² / 6`. -/
@[book "cor:fser-odd-squares"]
theorem fser_odd_squares :
    HasSum (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) ^ 2) (π ^ 2 / 8) ∧
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have hz : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (π ^ 2 / 6) := hasSum_zeta_two
  have hall : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hz
    simpa using h
  have heven : HasSum (fun k : ℕ => 1 / ((2 * k : ℕ) : ℝ) ^ 2) (π ^ 2 / 24) := by
    have h := hz.mul_left (1 / 4)
    rw [show (1 : ℝ) / 4 * (π ^ 2 / 6) = π ^ 2 / 24 by ring] at h
    convert h using 1
    funext k
    push_cast
    ring
  have hodd : Summable (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
    refine hall.summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    push_cast
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    gcongr
    linarith
  have ht : π ^ 2 / 24 + ∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = π ^ 2 / 6 := by
    rw [← heven.tsum_eq, ← hz.tsum_eq]
    exact tsum_even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) heven.summable hodd
  have hcast : (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) =
      fun k : ℕ => 1 / (2 * (k : ℝ) + 1) ^ 2 := by
    funext k
    simp
  refine ⟨?_, hall⟩
  rw [← hcast]
  convert hodd.hasSum using 1
  linarith

/-- For `0 ≤ x ≤ 2π`, `∑_{k ≥ 1} cos(kx) / k² = π² / 6 - πx / 2 + x² / 4`. -/
@[book "prop:fser-cosine-series"]
theorem fser_cosine_series {x : ℝ} (hx : x ∈ Icc 0 (2 * π)) :
    HasSum (fun k : ℕ => Real.cos ((k + 1 : ℕ) * x) / ((k + 1 : ℕ) : ℝ) ^ 2)
      (π ^ 2 / 6 - π * x / 2 + x ^ 2 / 4) := by
  have hy : x / (2 * π) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg hx.1 (by positivity)
    · rw [div_le_one (by positivity)]
      exact hx.2
  have h := hasSum_one_div_nat_pow_mul_cos one_ne_zero hy
  have h' := (hasSum_nat_add_iff' 1).mpr h
  convert h' using 1
  · ext k
    have : π ≠ 0 := Real.pi_ne_zero
    simp only [one_div]
    rw [div_eq_inv_mul]
    congr 2
    field_simp
  · have hb : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval (x / (2 * π)) =
        bernoulliFun 2 (x / (2 * π)) := rfl
    have : π ≠ 0 := Real.pi_ne_zero
    simp only [mul_one, hb, bernoulliFun_two, Finset.range_one, Finset.sum_singleton]
    norm_num [Nat.factorial]
    field_simp
    ring

/-! ### Convolution -/

/-- The convolution on the circle, `(f * g)(θ) = 1 / 2π ∫ f(θ - φ) g(φ) dφ`, as the integral over
the circle for the Haar measure of mass one. -/
@[book "def:fser-convolution"]
noncomputable def fserConvolution (f g : 𝕋 → ℂ) (θ : 𝕋) : ℂ :=
  ∫ φ, f (θ - φ) * g φ ∂haarAddCircle

end Math3.N8
