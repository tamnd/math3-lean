/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.SpecialFunctions.Arctan
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.CDF
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Math3.Core

/-!
# P1 Chapter 6: Continuous distributions

This module states and proves the results of Chapter 6 of the volume P1.

* A random variable is a function `X : Ω → ℝ` on a measurable space `Ω` with a probability
  measure `P`. The book says that `X` has a law `ν` when `HasLaw X ν P` holds, that is when the
  image measure `P.map X` is `ν`. A law with a density `f` is the measure
  `volume.withDensity (fun x => ENNReal.ofReal (f x))`.
* `clUniformPdf`, `clExpPdf`, `clNormalPdf`, `clGammaPdf`, `clBetaPdf`, `clChiSqPdf` and
  `clCauchyPdf` are the densities of the book, and `clUniformLaw` to `clCauchyLaw` are the laws
  with these densities. Each law equals the law of Mathlib (`volume[|Icc a b]`, `expMeasure`,
  `gaussianReal`, `gammaMeasure`, `betaMeasure`, `cauchyMeasure`).
* The facts of the uniform law, the moments of the exponential and gamma laws, the geometric
  limit, the lack of memory, and the minimum of independent exponential variables.
* The normal density integrates to 1, the standard normal law has mean 0 and variance 1, and
  affine maps keep the normal laws. `clPhi` is the standard normal distribution function.
* `clBeta` is the beta function as an integral, with its symmetry, its recursion and its values
  at integers, and the mean and the variance of the beta law.
* The lighthouse: the tangent of a uniform angle has a Cauchy law.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology Nat

namespace Math3.P1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Laws with a density -/

/-- The integral of `g` for the law with the density `f` is the integral of `f * g`. -/
theorem cl_integral_withDensity {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (g : ℝ → ℝ) :
    ∫ x, g x ∂(volume.withDensity fun x => ENNReal.ofReal (f x)) = ∫ x, f x * g x := by
  have h : (fun x => ENNReal.ofReal (f x)) = fun x => ((f x).toNNReal : ℝ≥0∞) := rfl
  rw [h, integral_withDensity_eq_integral_smul hf.real_toNNReal]
  congr 1
  ext x
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hf0 x)]

/-- The probability of a measurable set `s` under the law with the density `f` is the integral
of `f` over `s`. -/
theorem cl_withDensity_real_apply {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)).real s = ∫ x in s, f x := by
  rw [measureReal_def, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (ae_of_all _ fun x => hf0 x),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ => hf0 x)]

/-- The variance from the first two moments: if `∫ x dν = m₁` and `∫ x² dν = m₂ ≠ 0`, then a
variable with the law `ν` has the variance `m₂ - m₁²`. -/
theorem cl_variance_eq_of_moments {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : Ω → ℝ}
    (hX : HasLaw X ν P) {m₁ m₂ : ℝ} (h₁ : ∫ x, x ∂ν = m₁) (h₂ : ∫ x, x ^ 2 ∂ν = m₂)
    (hm₂ : m₂ ≠ 0) : Var[X; P] = m₂ - m₁ ^ 2 := by
  rw [hX.variance_eq]
  have hint : Integrable (fun x : ℝ => x ^ 2) ν := .of_integral_ne_zero (by rw [h₂]; exact hm₂)
  have hL : MemLp id 2 ν := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hint
  rw [variance_eq_sub hL]
  simp only [Pi.pow_apply, id_eq]
  rw [h₂, h₁]

/-- Two probability measures on `ℝ` that agree on all the rays `(x, ∞)` are equal. -/
theorem cl_ext_of_Ioi {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x, μ (Ioi x) = ν (Ioi x)) : μ = ν := by
  refine Measure.ext_of_Iic μ ν fun x => ?_
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    prob_compl_eq_one_sub measurableSet_Ioi, h]

/-! ### The uniform law -/

/-- **Definition (uniform distribution).** Let `a < b` be real numbers. A random variable `X`
has the uniform distribution on `[a, b]` if it has the density `f(x) = 1 / (b - a)` for
`a ≤ x ≤ b` and `f(x) = 0` otherwise. We write `X ∼ Unif(a, b)`. -/
@[book "def:uniform-law"]
noncomputable def clUniformPdf (a b x : ℝ) : ℝ :=
  if a ≤ x ∧ x ≤ b then 1 / (b - a) else 0

/-- **Definition (uniform distribution).** The law `Unif(a, b)`: the measure on `ℝ` with the
density `clUniformPdf a b`.

In Lean: `X ∼ Unif(a, b)` is `HasLaw X (clUniformLaw a b) P`. -/
@[book "def:uniform-law"]
noncomputable def clUniformLaw (a b : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (clUniformPdf a b x)

/-- The uniform law is the Lebesgue measure on `[a, b]`, times `1 / (b - a)`. -/
theorem clUniformLaw_eq_smul (a b : ℝ) :
    clUniformLaw a b = ENNReal.ofReal (1 / (b - a)) • volume.restrict (Icc a b) := by
  have h : (fun x => ENNReal.ofReal (clUniformPdf a b x)) =
      (Icc a b).indicator fun _ => ENNReal.ofReal (1 / (b - a)) := by
    ext x
    simp only [clUniformPdf, indicator, mem_Icc]
    split_ifs <;> simp
  rw [clUniformLaw, h, withDensity_indicator measurableSet_Icc, withDensity_const]

/-- The uniform law of the book is Mathlib's conditional measure `volume[|Icc a b]`. -/
theorem clUniformLaw_eq_cond {a b : ℝ} (hab : a < b) : clUniformLaw a b = volume[|Icc a b] := by
  rw [clUniformLaw_eq_smul, ProbabilityTheory.cond, Real.volume_Icc, one_div,
    ENNReal.ofReal_inv_of_pos (sub_pos.2 hab)]

/-- The measure of a set under the uniform law. -/
theorem clUniformLaw_apply (a b : ℝ) (s : Set ℝ) :
    clUniformLaw a b s = ENNReal.ofReal (1 / (b - a)) * volume (s ∩ Icc a b) := by
  rw [clUniformLaw_eq_smul, smul_apply, Measure.restrict_apply' measurableSet_Icc,
    smul_eq_mul]

/-- The uniform law is a probability measure. -/
theorem cl_isProbabilityMeasure_uniform {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (clUniformLaw a b) := by
  constructor
  rw [clUniformLaw_apply, univ_inter, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by have := sub_pos.2 hab; positivity),
    one_div_mul_cancel (sub_pos.2 hab).ne', ENNReal.ofReal_one]

/-- An integral for the uniform law is an integral over `[a, b]`, divided by `b - a`. -/
theorem cl_integral_uniform {a b : ℝ} (hab : a < b) (g : ℝ → ℝ) :
    ∫ x, g x ∂clUniformLaw a b = 1 / (b - a) * ∫ x in a..b, g x := by
  rw [clUniformLaw_eq_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by have := sub_pos.2 hab; positivity), smul_eq_mul,
    intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc]

/-- **Proposition (facts about the uniform law).** Let `X ∼ Unif(a, b)`.

1. For `a ≤ c ≤ d ≤ b`, `P(c ≤ X ≤ d) = (d - c) / (b - a)`.
2. If `U ∼ Unif(0, 1)`, then `a + (b - a) U ∼ Unif(a, b)`.
3. `E[X] = (a + b) / 2` and `Var(X) = (b - a)² / 12`. -/
@[book "prop:cl-uniform-facts"]
theorem cl_uniform_facts {a b : ℝ} (hab : a < b) {X : Ω → ℝ}
    (hX : HasLaw X (clUniformLaw a b) P) :
    (∀ c d, a ≤ c → c ≤ d → d ≤ b → P (X ⁻¹' Icc c d) = ENNReal.ofReal ((d - c) / (b - a))) ∧
    (∀ U : Ω → ℝ, HasLaw U (clUniformLaw 0 1) P →
      HasLaw (fun ω => a + (b - a) * U ω) (clUniformLaw a b) P) ∧
    P[X] = (a + b) / 2 ∧ Var[X; P] = (b - a) ^ 2 / 12 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have := cl_isProbabilityMeasure_uniform hab
  refine ⟨fun c d hac hcd hdb => ?_, fun U hU => ?_, ?_, ?_⟩
  · have h := hX.measure_eq (p := fun x => x ∈ Icc c d) measurableSet_Icc
    rw [show X ⁻¹' Icc c d = {ω | X ω ∈ Icc c d} from rfl, h, ofPred_mem_eq, clUniformLaw_apply,
      inter_eq_left.2 (Icc_subset_Icc hac hdb), Real.volume_Icc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · have hg : Measurable fun u : ℝ => a + (b - a) * u := by fun_prop
    refine HasLaw.comp (Y := fun u : ℝ => a + (b - a) * u) ⟨hg.aemeasurable, ?_⟩ hU
    ext s hs
    rw [Measure.map_apply hg hs, clUniformLaw_apply, clUniformLaw_apply]
    have hpre : (fun u : ℝ => a + (b - a) * u) ⁻¹' s ∩ Icc 0 1 =
        (fun u : ℝ => (b - a) * u) ⁻¹' ((fun y => a + y) ⁻¹' (s ∩ Icc a b)) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Icc]
      constructor
      · rintro ⟨h, h0, h1⟩
        exact ⟨h, by nlinarith, by nlinarith⟩
      · rintro ⟨h, h0, h1⟩
        refine ⟨h, ?_, ?_⟩
        · by_contra hu
          nlinarith [not_le.1 hu]
        · by_contra hu
          nlinarith [not_le.1 hu]
    rw [hpre, Real.volume_preimage_mul_left hba.ne', measure_preimage_add,
      abs_of_pos (inv_pos.2 hba), ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    congr 2
    ring
  · rw [hX.integral_eq, cl_integral_uniform hab, integral_id]
    field_simp
    ring
  · have h₁ : ∫ x, x ∂clUniformLaw a b = (a + b) / 2 := by
      rw [cl_integral_uniform hab, integral_id]
      field_simp
      ring
    have h₂ : ∫ x, x ^ 2 ∂clUniformLaw a b = (a ^ 2 + a * b + b ^ 2) / 3 := by
      rw [cl_integral_uniform hab, integral_pow]
      field_simp
      ring
    rw [cl_variance_eq_of_moments hX h₁ h₂ (by nlinarith [sq_nonneg (a + b), sq_pos_of_pos hba])]
    ring

/-! ### The exponential law -/

/-- **Definition (exponential distribution).** Let `λ > 0`. A random variable `X` has the
exponential distribution with the rate `λ` if it has the density `f(x) = λ e^(-λ x)` for
`x ≥ 0` and `f(x) = 0` for `x < 0`. We write `X ∼ Exp(λ)`. -/
@[book "def:exponential-law"]
noncomputable def clExpPdf (l x : ℝ) : ℝ :=
  if 0 ≤ x then l * exp (-(l * x)) else 0

/-- **Definition (exponential distribution).** The law `Exp(λ)`: the measure on `ℝ` with the
density `clExpPdf λ`.

In Lean: the rate is written `l`, and `X ∼ Exp(λ)` is `HasLaw X (clExpLaw l) P`. -/
@[book "def:exponential-law"]
noncomputable def clExpLaw (l : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (clExpPdf l x)

/-- The exponential density of the book is Mathlib's `exponentialPDFReal`. -/
theorem clExpPdf_eq (l : ℝ) : clExpPdf l = exponentialPDFReal l := by
  ext x
  simp [clExpPdf, exponentialPDFReal, gammaPDFReal]

/-- The exponential law of the book is Mathlib's `expMeasure`. -/
theorem clExpLaw_eq (l : ℝ) : clExpLaw l = expMeasure l := by
  rw [clExpLaw, clExpPdf_eq]
  rfl

/-- The exponential law is a probability measure. -/
theorem cl_isProbabilityMeasure_exp {l : ℝ} (hl : 0 < l) : IsProbabilityMeasure (clExpLaw l) := by
  rw [clExpLaw_eq]
  exact isProbabilityMeasure_expMeasure hl

/-- The tail of the exponential law: `P(X > t) = e^(-λ max(t, 0))`. -/
theorem cl_expLaw_Ioi {l : ℝ} (hl : 0 < l) (t : ℝ) :
    clExpLaw l (Ioi t) = ENNReal.ofReal (exp (-(l * max t 0))) := by
  have := isProbabilityMeasure_expMeasure hl
  rw [clExpLaw_eq, ← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (cdf_nonneg _ _), cdf_expMeasure_eq hl]
  congr 1
  split_ifs with h
  · rw [max_eq_left h]
    ring
  · rw [max_eq_right (not_le.1 h).le]
    simp

/-! ### The gamma law -/

/-- **Definition (gamma distribution).** Let `α > 0` and `λ > 0`. A random variable `X` has
the gamma distribution with the shape `α` and the rate `λ` if it has the density
`f(x) = λ^α / Γ(α) · x^(α - 1) e^(-λ x)` for `x > 0` and `f(x) = 0` for `x ≤ 0`. We write
`X ∼ Gamma(α, λ)`. -/
@[book "def:gamma-law"]
noncomputable def clGammaPdf (α l x : ℝ) : ℝ :=
  if 0 < x then l ^ α / Gamma α * x ^ (α - 1) * exp (-(l * x)) else 0

/-- **Definition (gamma distribution).** The law `Gamma(α, λ)`: the measure on `ℝ` with the
density `clGammaPdf α λ`.

In Lean: the rate is written `l`. -/
@[book "def:gamma-law"]
noncomputable def clGammaLaw (α l : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (clGammaPdf α l x)

/-- The gamma law of the book is Mathlib's `gammaMeasure`. The densities differ only at `0`. -/
theorem clGammaLaw_eq (α l : ℝ) : clGammaLaw α l = gammaMeasure α l := by
  rw [clGammaLaw, gammaMeasure]
  refine withDensity_congr_ae ?_
  have h0 : ∀ᵐ x : ℝ, x ≠ 0 := (countable_singleton (0 : ℝ)).ae_notMem volume
  filter_upwards [h0] with x hx
  simp only [clGammaPdf, gammaPDF, gammaPDFReal]
  rcases hx.lt_or_gt with h | h
  · simp [not_lt.2 h.le, not_le.2 h]
  · simp [h, h.le]

/-- The moments of Mathlib's gamma law, through the gamma function. -/
theorem cl_integral_rpow_gammaMeasure {α l s : ℝ} (hα : 0 < α) (hl : 0 < l) (hs : -α < s) :
    ∫ x, x ^ s ∂gammaMeasure α l = Gamma (α + s) / (Gamma α * l ^ s) := by
  rw [gammaMeasure, show gammaPDF α l = fun x => ENNReal.ofReal (gammaPDFReal α l x) from rfl,
    cl_integral_withDensity (measurable_gammaPDFReal α l) (gammaPDFReal_nonneg hα hl)]
  have h1 : (fun x => gammaPDFReal α l x * x ^ s) =ᵐ[volume]
      (Ioi 0).indicator fun x => l ^ α / Gamma α * (x ^ (α + s - 1) * exp (-(l * x))) := by
    have h0 : ∀ᵐ x : ℝ, x ≠ 0 := (countable_singleton (0 : ℝ)).ae_notMem volume
    filter_upwards [h0] with x hx
    rcases hx.lt_or_gt with h | h
    · rw [indicator_of_notMem (show x ∉ Ioi 0 from not_lt.2 h.le)]
      simp [gammaPDFReal, not_le.2 h]
    · rw [indicator_of_mem (show x ∈ Ioi 0 from h), gammaPDFReal, ite_eq_left h.le,
        show α + s - 1 = (α - 1) + s by ring, rpow_add h]
      ring
  rw [integral_congr_ae h1, integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hl, div_rpow zero_le_one hl.le, one_rpow,
    rpow_add hl]
  have hG := (Gamma_pos_of_pos hα).ne'
  have h2 := (rpow_pos_of_pos hl α).ne'
  have h3 := (rpow_pos_of_pos hl s).ne'
  field_simp

/-- **Theorem (moments of the gamma law).** Let `X ∼ Gamma(α, λ)` and let `s > -α` be real.
Then `E[X^s] = Γ(α + s) / (Γ(α) λ^s)`. In particular `E[X] = α / λ` and `Var(X) = α / λ²`. -/
@[book "thm:gamma-mean-variance"]
theorem cl_gamma_moments {α l : ℝ} (hα : 0 < α) (hl : 0 < l) {X : Ω → ℝ}
    (hX : HasLaw X (clGammaLaw α l) P) :
    (∀ s, -α < s → ∫ ω, X ω ^ s ∂P = Gamma (α + s) / (Gamma α * l ^ s)) ∧
    P[X] = α / l ∧ Var[X; P] = α / l ^ 2 := by
  rw [clGammaLaw_eq] at hX
  have := isProbabilityMeasure_gammaMeasure hα hl
  have hG := (Gamma_pos_of_pos hα).ne'
  have h1 : ∫ x, x ∂gammaMeasure α l = α / l := by
    have h := cl_integral_rpow_gammaMeasure hα hl (s := 1) (by linarith)
    simp only [rpow_one] at h
    rw [h, Gamma_add_one hα.ne']
    field_simp
  have h2 : ∫ x, x ^ 2 ∂gammaMeasure α l = (α + 1) * α / l ^ 2 := by
    have h := cl_integral_rpow_gammaMeasure hα hl (s := 2) (by linarith)
    simp only [rpow_two] at h
    rw [h, show α + 2 = (α + 1) + 1 by ring, Gamma_add_one (by linarith),
      Gamma_add_one hα.ne']
    field_simp
  refine ⟨fun s hs => ?_, by rw [hX.integral_eq, h1], ?_⟩
  · rw [← cl_integral_rpow_gammaMeasure hα hl hs]
    exact hX.integral_comp (f := fun x : ℝ => x ^ s) (by fun_prop)
  · rw [cl_variance_eq_of_moments hX h1 h2 (by positivity)]
    field_simp
    ring

/-- **Proposition (moments of the exponential law).** Let `X ∼ Exp(λ)` and let `s > -1` be
real. Then `E[X^s] = Γ(s + 1) / λ^s`. In particular `E[X^k] = k! / λ^k` for integers `k ≥ 0`,
`E[X] = 1 / λ` and `Var(X) = 1 / λ²`. -/
@[book "prop:cl-exponential-moments"]
theorem cl_exponential_moments {l : ℝ} (hl : 0 < l) {X : Ω → ℝ}
    (hX : HasLaw X (clExpLaw l) P) :
    (∀ s, -1 < s → ∫ ω, X ω ^ s ∂P = Gamma (s + 1) / l ^ s) ∧
    (∀ k : ℕ, ∫ ω, X ω ^ k ∂P = k ! / l ^ k) ∧ P[X] = 1 / l ∧ Var[X; P] = 1 / l ^ 2 := by
  have hX' : HasLaw X (clGammaLaw 1 l) P := by
    rw [clGammaLaw_eq]
    rw [clExpLaw_eq] at hX
    exact hX
  obtain ⟨hs, hm, hv⟩ := cl_gamma_moments one_pos hl hX'
  have hs' : ∀ s, -1 < s → ∫ ω, X ω ^ s ∂P = Gamma (s + 1) / l ^ s := fun s h => by
    rw [hs s h, Gamma_one, one_mul, add_comm]
  refine ⟨hs', fun k => ?_, hm, hv⟩
  have h := hs' k (by have := k.cast_nonneg (α := ℝ); linarith)
  simp only [rpow_natCast, Gamma_nat_eq_factorial] at h
  exact h

/-! ### The geometric limit -/

/-- The geometric law `Geom(p)` of Chapter 5 on `{1, 2, ...}`: the image of Mathlib's
`geometricMeasure`, which counts the failures before the first success, under `k ↦ k + 1`. -/
noncomputable def clGeomLaw (p : ℝ) : Measure ℕ :=
  (geometricMeasure (projIcc 0 1 zero_le_one p)).map (· + 1)

/-- The distribution function of `G / n` for `G ∼ Geom(p)`: `P(G / n ≤ t) = 1 - (1 - p)^⌊n t⌋`. -/
theorem cl_geomLaw_real_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (clGeomLaw p).real {k | (k : ℝ) / n ≤ t} = 1 - (1 - p) ^ ⌊n * t⌋₊ := by
  set q : unitInterval := projIcc 0 1 zero_le_one p with hqdef
  have hq : (q : ℝ) = p := by rw [hqdef, projIcc_of_mem _ ⟨hp0.le, hp1⟩]
  have hq0 : q ≠ 0 := by
    intro h
    rw [h] at hq
    simp only [Set.Icc.coe_zero] at hq
    linarith
  rw [clGeomLaw, ← hqdef, map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hset : (fun k : ℕ => k + 1) ⁻¹' {k : ℕ | (k : ℝ) / n ≤ t} =
      ↑(Finset.range ⌊n * t⌋₊) := by
    ext j
    simp only [mem_preimage, mem_ofPred_eq, Finset.coe_range, mem_Iio]
    rw [div_le_iff₀ (by exact_mod_cast hn), Nat.lt_iff_add_one_le, Nat.le_floor_iff' (by omega)]
    push_cast
    rw [mul_comm]
  rw [hset, ← sum_measureReal_singleton]
  simp_rw [geometricMeasure_real_singleton hq0, hq]
  have h := geom_sum_mul (1 - p) ⌊n * t⌋₊
  rw [show (1 - p - 1) = -p by ring, mul_neg] at h
  rw [← Finset.sum_mul]
  linarith

/-- The mean of `G / n` for `G ∼ Geom(λ / n)` is `1 / λ`. -/
theorem cl_geomLaw_mean {l : ℝ} (hl : 0 < l) {n : ℕ} (hn : l < n) :
    ∫ k, (k : ℝ) / n ∂clGeomLaw (l / n) = 1 / l := by
  have hn0 : (0 : ℝ) < n := hl.trans hn
  set p := l / n with hpdef
  have hp0 : 0 < p := div_pos hl hn0
  have hp1 : p ≤ 1 := (div_le_one hn0).2 hn.le
  set q : unitInterval := projIcc 0 1 zero_le_one p with hqdef
  have hq : (q : ℝ) = p := by rw [hqdef, projIcc_of_mem _ ⟨hp0.le, hp1⟩]
  have hq0 : q ≠ 0 := by
    intro h
    rw [h] at hq
    simp only [Set.Icc.coe_zero] at hq
    linarith
  rw [clGeomLaw, ← hqdef, integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, integral_geometricMeasure hq0, hq]
  have hr : ‖1 - p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h2 := hasSum_geometric_of_lt_one (r := 1 - p) (by linarith) (by linarith)
  have h3 := (h1.add h2).mul_left (p / n)
  have h4 : HasSum (fun j : ℕ => ((1 - p) ^ j * p) • (((j + 1 : ℕ) : ℝ) / n)) (1 / l) := by
    convert h3 using 1
    · ext j
      push_cast
      rw [smul_eq_mul]
      ring
    · rw [show (1 : ℝ) - (1 - p) = p by ring, hpdef]
      field_simp
      ring
  exact h4.tsum_eq

/-- `(1 - λ/n)^⌊n t⌋ → e^(-λ t)` for `t ≥ 0`. -/
theorem cl_tendsto_one_sub_div_pow_floor {l t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (1 - l / n) ^ ⌊n * t⌋₊) atTop (𝓝 (exp (-(l * t)))) := by
  have hA : Tendsto (fun n : ℕ => (⌊n * t⌋₊ : ℝ) / n) atTop (𝓝 t) := by
    have h := (tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, mul_comm t]
  have hB : Tendsto (fun n : ℕ => (n : ℝ) * log (1 - l / n)) atTop (𝓝 (-l)) := by
    have h := (tendsto_one_add_div_pow_exp (-l)).log (exp_pos _).ne'
    rw [log_exp] at h
    refine h.congr fun n => ?_
    rw [log_pow, neg_div, ← sub_eq_add_neg]
  have hC := (Real.continuous_exp.tendsto _).comp (hA.mul hB)
  rw [show t * -l = -(l * t) by ring] at hC
  refine hC.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop l,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)] with n hn hn0
  have hpos : 0 < 1 - l / n := by
    rw [sub_pos, div_lt_one hn0]
    exact hn
  simp only [Function.comp_apply]
  rw [← exp_log (pow_pos hpos _), log_pow]
  congr 1
  field_simp

/-- **Proposition (the exponential law as a limit of geometric laws).** Let `λ > 0`, and for
each integer `n > λ` let `G_n ∼ Geom(λ / n)`. Then for each real `t`,
`P(G_n / n ≤ t) → F(t)` as `n → ∞`, where `F` is the distribution function of `Exp(λ)`. Also
`E[G_n / n] = 1 / λ` for each `n`.

In Lean: `G n` is defined for all `n`, and only the values with `n > λ` carry a hypothesis. -/
@[book "prop:exponential-geometric-limit"]
theorem cl_exponential_geometric_limit {l : ℝ} (hl : 0 < l) {G : ℕ → Ω → ℕ}
    (hG : ∀ n : ℕ, l < n → HasLaw (G n) (clGeomLaw (l / n)) P) :
    (∀ t : ℝ, Tendsto (fun n : ℕ => P.real {ω | (G n ω : ℝ) / n ≤ t}) atTop
      (𝓝 (cdf (clExpLaw l) t))) ∧
    ∀ n : ℕ, l < n → ∫ ω, (G n ω : ℝ) / n ∂P = 1 / l := by
  refine ⟨fun t => ?_, fun n hn => ?_⟩
  · have hev : ∀ᶠ n : ℕ in atTop,
        1 - (1 - l / n) ^ ⌊n * t⌋₊ = P.real {ω | (G n ω : ℝ) / n ≤ t} := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop l] with n hn
      have hn0 : (0 : ℝ) < n := hl.trans hn
      rw [(hG n hn).measureReal_eq (p := fun k : ℕ => (k : ℝ) / n ≤ t) MeasurableSet.of_discrete,
        cl_geomLaw_real_le (div_pos hl hn0) ((div_le_one hn0).2 hn.le) (by exact_mod_cast hn0)]
    rw [clExpLaw_eq, cdf_expMeasure_eq hl]
    refine Tendsto.congr' hev ?_
    split_ifs with ht
    · exact tendsto_const_nhds.sub (cl_tendsto_one_sub_div_pow_floor ht)
    · have h0 : ∀ n : ℕ, ⌊n * t⌋₊ = 0 := fun n =>
        Nat.floor_eq_zero.2 (by nlinarith [n.cast_nonneg (α := ℝ), not_le.1 ht])
      simp only [h0, pow_zero, sub_self]
      exact tendsto_const_nhds
  · rw [← cl_geomLaw_mean hl hn]
    exact (hG n hn).integral_comp (f := fun k : ℕ => (k : ℝ) / n)
      Measurable.of_discrete.aestronglyMeasurable

/-! ### No memory -/

/-- **Theorem (the exponential law has no memory).** Let `X ∼ Exp(λ)`. Then for all
`s, t ≥ 0`, `P(X > s + t | X > s) = P(X > t)`. Moreover, for `s ≥ 0`, the conditional law of
`X - s` given `X > s` is again `Exp(λ)`.

In Lean: the conditional probability given `X > s` is Mathlib's `P[|X ⁻¹' Ioi s]`. -/
@[book "thm:exponential-memoryless"]
theorem cl_exponential_memoryless {l : ℝ} (hl : 0 < l) {X : Ω → ℝ} (hXm : Measurable X)
    (hX : HasLaw X (clExpLaw l) P) :
    (∀ s t, 0 ≤ s → 0 ≤ t → P[|X ⁻¹' Ioi s] (X ⁻¹' Ioi (s + t)) = P (X ⁻¹' Ioi t)) ∧
    ∀ s, 0 ≤ s → HasLaw (fun ω => X ω - s) (clExpLaw l) P[|X ⁻¹' Ioi s] := by
  have := cl_isProbabilityMeasure_exp hl
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have htail : ∀ t, P (X ⁻¹' Ioi t) = ENNReal.ofReal (exp (-(l * max t 0))) := fun t => by
    rw [← cl_expLaw_Ioi hl t, ← hX.map_eq, Measure.map_apply hXm measurableSet_Ioi]
  have hpart1 : ∀ s t, 0 ≤ s → 0 ≤ t →
      P[|X ⁻¹' Ioi s] (X ⁻¹' Ioi (s + t)) = P (X ⁻¹' Ioi t) := by
    intro s t hs ht
    rw [cond_apply (hXm measurableSet_Ioi), ← preimage_inter, Ioi_inter_Ioi,
      sup_eq_right.2 (by linarith : s ≤ s + t), htail, htail, htail, max_eq_left hs,
      max_eq_left (by linarith), max_eq_left ht, ← ENNReal.ofReal_inv_of_pos (exp_pos _),
      ← ENNReal.ofReal_mul (by positivity), ← exp_neg, ← exp_add]
    congr 2
    ring
  refine ⟨hpart1, fun s hs => ?_⟩
  have hA : P (X ⁻¹' Ioi s) ≠ 0 := by
    rw [htail]
    simp [exp_pos]
  have : IsProbabilityMeasure P[|X ⁻¹' Ioi s] := cond_isProbabilityMeasure hA
  have hm : Measurable fun ω => X ω - s := hXm.sub_const s
  have : IsProbabilityMeasure ((P[|X ⁻¹' Ioi s]).map fun ω => X ω - s) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ⟨hm.aemeasurable, cl_ext_of_Ioi fun x => ?_⟩
  rw [Measure.map_apply hm measurableSet_Ioi, cl_expLaw_Ioi hl]
  have hpre : (fun ω => X ω - s) ⁻¹' Ioi x = X ⁻¹' Ioi (s + x) := by
    ext ω
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [hpre]
  rcases le_or_gt 0 x with hx | hx
  · rw [hpart1 s x hs hx, htail]
  · rw [max_eq_right hx.le, mul_zero, neg_zero, exp_zero, ENNReal.ofReal_one]
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = P[|X ⁻¹' Ioi s] (X ⁻¹' Ioi s) := (cond_apply_self hA
          (measure_ne_top _ _)).symm
      _ ≤ P[|X ⁻¹' Ioi s] (X ⁻¹' Ioi (s + x)) :=
          measure_mono (preimage_mono (Ioi_subset_Ioi (by linarith)))

/-! ### The minimum of independent exponential variables -/

/-- **Proposition (the minimum of independent exponentials).** Let `X₁, ..., Xₙ` be independent
with `Xᵢ ∼ Exp(λᵢ)`. Then `min(X₁, ..., Xₙ) ∼ Exp(λ₁ + ... + λₙ)`.

In Lean: the indices run over `Fin n` with `n ≥ 1`, and the minimum is `⨅ i, X i ω`. -/
@[book "prop:cl-exponential-minimum"]
theorem cl_exponential_minimum {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ} {l : Fin n → ℝ}
    (hl : ∀ i, 0 < l i) (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (clExpLaw (l i)) P) :
    HasLaw (fun ω => ⨅ i, X i ω) (clExpLaw (∑ i, l i)) P := by
  have hm : Measurable fun ω => ⨅ i, X i ω := Measurable.iInf hXm
  have hsum : 0 < ∑ i, l i := Finset.sum_pos (fun i _ => hl i) Finset.univ_nonempty
  have := cl_isProbabilityMeasure_exp hsum
  have := cl_isProbabilityMeasure_exp (hl 0)
  have : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure
  have : IsProbabilityMeasure (P.map fun ω => ⨅ i, X i ω) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ⟨hm.aemeasurable, cl_ext_of_Ioi fun t => ?_⟩
  rw [Measure.map_apply hm measurableSet_Ioi, cl_expLaw_Ioi hsum]
  have hpre : (fun ω => ⨅ i, X i ω) ⁻¹' Ioi t =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)), X i ⁻¹' Ioi t := by
    ext ω
    simp only [mem_preimage, mem_Ioi, Finset.mem_univ, iInter_true, mem_iInter]
    constructor
    · intro h i
      exact h.trans_le (ciInf_le (Finite.bddBelow_range _) i)
    · intro h
      obtain ⟨i, hi⟩ := (range_nonempty fun i => X i ω).csInf_mem (finite_range _)
      rw [← sInf_range, ← hi]
      exact h i
  rw [hpre, hind.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => Ioi t)
    (fun i _ => measurableSet_Ioi)]
  have htail : ∀ i, P (X i ⁻¹' Ioi t) = ENNReal.ofReal (exp (-(l i * max t 0))) := fun i => by
    rw [← cl_expLaw_Ioi (hl i) t, ← (hX i).map_eq, Measure.map_apply (hXm i) measurableSet_Ioi]
  simp_rw [htail]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (exp_pos _).le), ← exp_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib]

/-! ### The normal law -/

/-- **Definition (normal distribution).** Let `μ ∈ ℝ` and `σ > 0`. A random variable `X` has
the normal distribution with the parameters `μ` and `σ²` if it has the density
`f(x) = 1 / (σ √(2π)) · exp(-(x - μ)² / (2σ²))`. We write `X ∼ N(μ, σ²)`. -/
@[book "def:normal-law"]
noncomputable def clNormalPdf (μ σ x : ℝ) : ℝ :=
  1 / (σ * √(2 * π)) * exp (-((x - μ) ^ 2 / (2 * σ ^ 2)))

/-- **Definition (normal distribution).** The standard normal density
`φ(x) = 1 / √(2π) · e^(-x²/2)`, the density of `N(0, 1)`. -/
@[book "def:normal-law"]
noncomputable def clStdNormalPdf (x : ℝ) : ℝ :=
  1 / √(2 * π) * exp (-(x ^ 2 / 2))

/-- **Definition (normal distribution).** The law `N(μ, σ²)`: the measure on `ℝ` with the
density `clNormalPdf μ σ`.

In Lean: the law takes the standard deviation `σ`, not the variance `σ²`. -/
@[book "def:normal-law"]
noncomputable def clNormalLaw (μ σ : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (clNormalPdf μ σ x)

/-- The standard normal density is the normal density with `μ = 0` and `σ = 1`. -/
theorem clStdNormalPdf_eq : clStdNormalPdf = clNormalPdf 0 1 := by
  ext x
  simp [clStdNormalPdf, clNormalPdf]

/-- The variance `σ²` as an element of `ℝ≥0` is not `0` when `σ > 0`. -/
theorem cl_toNNReal_sq_ne_zero {σ : ℝ} (hσ : 0 < σ) : (σ ^ 2).toNNReal ≠ 0 := by
  rw [Ne, Real.toNNReal_eq_zero, not_le]
  positivity

/-- The normal density of the book is Mathlib's `gaussianPDFReal` with the variance `σ²`. -/
theorem clNormalPdf_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    clNormalPdf μ σ = gaussianPDFReal μ (σ ^ 2).toNNReal := by
  ext x
  rw [clNormalPdf, gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg σ),
    show 2 * π * σ ^ 2 = σ ^ 2 * (2 * π) by ring, sqrt_mul (sq_nonneg σ), sqrt_sq hσ.le,
    one_div, neg_div]

/-- The normal law of the book is Mathlib's `gaussianReal` with the variance `σ²`. -/
theorem clNormalLaw_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    clNormalLaw μ σ = gaussianReal μ (σ ^ 2).toNNReal := by
  rw [clNormalLaw, clNormalPdf_eq μ hσ, gaussianReal_of_var_ne_zero _ (cl_toNNReal_sq_ne_zero hσ)]
  rfl

/-- **Theorem (the normal density integrates to 1).** For all `μ ∈ ℝ` and `σ > 0`, the normal
density `f` satisfies `∫_{-∞}^{∞} f(x) dx = 1`. -/
@[book "thm:normal-density-integrates"]
theorem cl_normal_density_integrates (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, clNormalPdf μ σ x = 1 := by
  rw [clNormalPdf_eq μ hσ]
  exact integral_gaussianPDFReal_eq_one μ (cl_toNNReal_sq_ne_zero hσ)

/-- The standard normal law is Mathlib's `gaussianReal 0 1`. -/
theorem clNormalLaw_zero_one : clNormalLaw 0 1 = gaussianReal 0 1 := by
  rw [clNormalLaw_eq 0 one_pos]
  simp

/-- **Proposition (mean and variance of the standard normal law).** If `Z ∼ N(0, 1)`, then
`E[Z] = 0` and `Var(Z) = 1`. -/
@[book "prop:cl-standard-normal-moments"]
theorem cl_standard_normal_moments {Z : Ω → ℝ} (hZ : HasLaw Z (clNormalLaw 0 1) P) :
    P[Z] = 0 ∧ Var[Z; P] = 1 := by
  rw [clNormalLaw_zero_one] at hZ
  refine ⟨by rw [hZ.integral_eq, integral_id_gaussianReal], ?_⟩
  rw [hZ.variance_eq, variance_id_gaussianReal]
  simp

/-- An affine map of a normal variable, the general case. -/
theorem cl_normal_affine_aux {μ σ : ℝ} (hσ : 0 < σ) {X : Ω → ℝ}
    (hX : HasLaw X (clNormalLaw μ σ) P) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    HasLaw (fun ω => a * X ω + b) (clNormalLaw (a * μ + b) (|a| * σ)) P := by
  rw [clNormalLaw_eq μ hσ] at hX
  have hσ' : 0 < |a| * σ := mul_pos (abs_pos.2 ha) hσ
  rw [clNormalLaw_eq _ hσ']
  have h := gaussianReal_add_const (gaussianReal_const_mul hX a) b
  convert h using 2
  ext
  simp only [mul_pow, sq_abs, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (sq_nonneg σ)]
  exact Real.coe_toNNReal _ (by positivity)

/-- **Theorem (affine maps of normal variables).** Let `X ∼ N(μ, σ²)`, and let `a ≠ 0` and `b`
be real numbers. Then `aX + b ∼ N(aμ + b, a²σ²)`. In particular, `Z = (X - μ) / σ ∼ N(0, 1)`,
and if `Z ∼ N(0, 1)`, then `μ + σZ ∼ N(μ, σ²)`.

In Lean: the law takes the standard deviation, so `N(aμ + b, a²σ²)` is
`clNormalLaw (a * μ + b) (|a| * σ)`. -/
@[book "thm:normal-affine"]
theorem cl_normal_affine {μ σ : ℝ} (hσ : 0 < σ) {X : Ω → ℝ}
    (hX : HasLaw X (clNormalLaw μ σ) P) :
    (∀ a b : ℝ, a ≠ 0 → HasLaw (fun ω => a * X ω + b) (clNormalLaw (a * μ + b) (|a| * σ)) P) ∧
    HasLaw (fun ω => (X ω - μ) / σ) (clNormalLaw 0 1) P ∧
    ∀ Z : Ω → ℝ, HasLaw Z (clNormalLaw 0 1) P →
      HasLaw (fun ω => μ + σ * Z ω) (clNormalLaw μ σ) P := by
  refine ⟨fun a b ha => cl_normal_affine_aux hσ hX ha b, ?_, fun Z hZ => ?_⟩
  · have h := cl_normal_affine_aux hσ hX (inv_ne_zero hσ.ne') (-μ / σ)
    rw [abs_of_pos (inv_pos.2 hσ), inv_mul_cancel₀ hσ.ne',
      show σ⁻¹ * μ + -μ / σ = 0 by ring] at h
    convert h using 2 with ω
    ring
  · have h := cl_normal_affine_aux one_pos hZ hσ.ne' μ
    rw [abs_of_pos hσ, mul_one, mul_zero, zero_add] at h
    convert h using 2 with ω
    ring

/-! ### The standard normal distribution function -/

/-- **Definition (the standard normal distribution function).** The distribution function of
`N(0, 1)` is `Φ(x) = ∫_{-∞}^x φ(t) dt = 1 / √(2π) ∫_{-∞}^x e^(-t²/2) dt`. -/
@[book "def:standard-normal-cdf"]
noncomputable def clPhi (x : ℝ) : ℝ :=
  ∫ t in Iic x, clStdNormalPdf t

/-- `Φ` is the distribution function `cdf (gaussianReal 0 1)` of Mathlib. -/
theorem clPhi_eq_cdf (x : ℝ) : clPhi x = cdf (gaussianReal 0 1) x := by
  rw [cdf_eq_real, ← clNormalLaw_zero_one, clNormalLaw,
    cl_withDensity_real_apply (fun y => ?_) ?_ measurableSet_Iic, clPhi, clStdNormalPdf_eq]
  · rw [clNormalPdf_eq 0 one_pos]
    exact integrable_gaussianPDFReal _ _
  · rw [clNormalPdf_eq 0 one_pos]
    exact gaussianPDFReal_nonneg _ _ _

/-! ### The beta function and the beta law -/

/-- The beta function `B(α, β) = ∫_0^1 x^(α - 1) (1 - x)^(β - 1) dx`. -/
noncomputable def clBeta (α β : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (α - 1) * (1 - x) ^ (β - 1)

/-- The beta function as an integral equals `Γ(α) Γ(β) / Γ(α + β)`, Mathlib's
`ProbabilityTheory.beta`. -/
theorem clBeta_eq_beta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    clBeta α β = ProbabilityTheory.beta α β := by
  rw [beta_eq_betaIntegralReal α β hα hβ, Complex.betaIntegral]
  have h : ∫ x in (0 : ℝ)..1, (x : ℂ) ^ ((α : ℂ) - 1) * (1 - (x : ℂ)) ^ ((β : ℂ) - 1) =
      ((clBeta α β : ℝ) : ℂ) := by
    rw [clBeta, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow hx.1,
      Complex.ofReal_cpow (sub_nonneg.2 hx.2), Complex.ofReal_sub, Complex.ofReal_one]
  rw [h, Complex.ofReal_re]

/-- **Proposition (the beta function).** Let `α, β > 0`. Then:

1. `B(α, β) = B(β, α)`;
2. `B(α + 1, β) = α / (α + β) · B(α, β)`;
3. for integers `m, n ≥ 1`, `B(m, n) = (m - 1)! (n - 1)! / (m + n - 1)!`. -/
@[book "prop:cl-beta-function"]
theorem cl_beta_function {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    clBeta α β = clBeta β α ∧ clBeta (α + 1) β = α / (α + β) * clBeta α β ∧
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      clBeta m n = ((m - 1)! * (n - 1)! / (m + n - 1)! : ℝ) := by
  refine ⟨?_, ?_, fun m n hm hn => ?_⟩
  · rw [clBeta_eq_beta hα hβ, clBeta_eq_beta hβ hα, ProbabilityTheory.beta,
      ProbabilityTheory.beta, mul_comm, add_comm]
  · rw [clBeta_eq_beta (by linarith) hβ, clBeta_eq_beta hα hβ, ProbabilityTheory.beta,
      ProbabilityTheory.beta, Gamma_add_one hα.ne', show α + 1 + β = (α + β) + 1 by ring,
      Gamma_add_one (by linarith)]
    have h1 := (Gamma_pos_of_pos (add_pos hα hβ)).ne'
    have h2 : α + β ≠ 0 := by linarith
    field_simp
  · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [clBeta_eq_beta (by positivity) (by positivity), ProbabilityTheory.beta,
      show m + 1 + (n + 1) - 1 = (m + n) + 1 by omega]
    simp only [Nat.add_sub_cancel]
    push_cast
    rw [show (m : ℝ) + 1 + (n + 1) = ((m + n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Gamma_nat_eq_factorial, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial]

/-- **Definition (beta distribution).** Let `α > 0` and `β > 0`. A random variable `X` has the
beta distribution with the parameters `α` and `β` if it has the density
`f(x) = x^(α - 1) (1 - x)^(β - 1) / B(α, β)` for `0 < x < 1` and `f(x) = 0` otherwise. We
write `X ∼ Beta(α, β)`. -/
@[book "def:beta-law"]
noncomputable def clBetaPdf (α β x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then x ^ (α - 1) * (1 - x) ^ (β - 1) / clBeta α β else 0

/-- **Definition (beta distribution).** The law `Beta(α, β)`: the measure on `ℝ` with the
density `clBetaPdf α β`. -/
@[book "def:beta-law"]
noncomputable def clBetaLaw (α β : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (clBetaPdf α β x)

/-- The beta density of the book is Mathlib's `betaPDFReal`. -/
theorem clBetaPdf_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : clBetaPdf α β = betaPDFReal α β := by
  ext x
  rw [clBetaPdf, betaPDFReal, clBeta_eq_beta hα hβ]
  split_ifs
  · ring
  · rfl

/-- The beta law of the book is Mathlib's `betaMeasure`. -/
theorem clBetaLaw_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : clBetaLaw α β = betaMeasure α β := by
  rw [clBetaLaw, clBetaPdf_eq hα hβ]
  rfl

/-- The integral of `x^k` for the beta law is `B(α + k, β) / B(α, β)`. -/
theorem cl_integral_pow_betaLaw {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    ∫ x, x ^ k ∂clBetaLaw α β = clBeta (α + k) β / clBeta α β := by
  have hB : 0 < clBeta α β := by
    rw [clBeta_eq_beta hα hβ]
    exact beta_pos hα hβ
  have hmeas : Measurable (clBetaPdf α β) := by
    rw [clBetaPdf_eq hα hβ]
    exact measurable_betaPDFReal α β
  have hnn : ∀ x, 0 ≤ clBetaPdf α β x := fun x => by
    rw [clBetaPdf]
    split_ifs with h
    · exact div_nonneg (mul_nonneg (rpow_nonneg h.1.le _) (rpow_nonneg (by linarith [h.2]) _))
        hB.le
    · exact le_rfl
  rw [clBetaLaw, cl_integral_withDensity hmeas hnn]
  have h1 : (fun x => clBetaPdf α β x * x ^ k) =
      (Ioo 0 1).indicator fun x => x ^ (α - 1) * (1 - x) ^ (β - 1) / clBeta α β * x ^ k := by
    ext x
    simp only [clBetaPdf, indicator, mem_Ioo]
    split_ifs <;> simp
  have h2 : clBeta (α + k) β / clBeta α β =
      ∫ x in (0 : ℝ)..1, x ^ (α + k - 1) * (1 - x) ^ (β - 1) / clBeta α β := by
    rw [intervalIntegral.integral_div]
    rfl
  rw [h1, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, h2]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
  rw [uIoc_of_le zero_le_one] at hx
  rw [show α + (k : ℝ) - 1 = (α - 1) + k by ring, rpow_add hx.1, rpow_natCast]
  ring

/-- **Proposition (mean and variance of the beta law).** If `X ∼ Beta(α, β)`, then
`E[X] = α / (α + β)` and `Var(X) = αβ / ((α + β)² (α + β + 1))`. -/
@[book "prop:cl-beta-moments"]
theorem cl_beta_moments {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {X : Ω → ℝ}
    (hX : HasLaw X (clBetaLaw α β) P) :
    P[X] = α / (α + β) ∧ Var[X; P] = α * β / ((α + β) ^ 2 * (α + β + 1)) := by
  have : IsProbabilityMeasure (clBetaLaw α β) := by
    rw [clBetaLaw_eq hα hβ]
    exact isProbabilityMeasureBeta hα hβ
  have hB : 0 < clBeta α β := by
    rw [clBeta_eq_beta hα hβ]
    exact beta_pos hα hβ
  have hrec := (cl_beta_function hα hβ).2.1
  have hrec' := (cl_beta_function (by linarith : 0 < α + 1) hβ).2.1
  have h1 : ∫ x, x ∂clBetaLaw α β = α / (α + β) := by
    have h := cl_integral_pow_betaLaw hα hβ 1
    simp only [pow_one, Nat.cast_one] at h
    rw [h, hrec]
    field_simp
  have h2 : ∫ x, x ^ 2 ∂clBetaLaw α β = (α + 1) * α / ((α + β + 1) * (α + β)) := by
    have h := cl_integral_pow_betaLaw hα hβ 2
    rw [h, show α + ((2 : ℕ) : ℝ) = α + 1 + 1 by push_cast; ring, hrec', hrec]
    have : α + β ≠ 0 := by linarith
    have : α + 1 + β ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨by rw [hX.integral_eq, h1], ?_⟩
  rw [cl_variance_eq_of_moments hX h1 h2 (by positivity)]
  have : α + β ≠ 0 := by linarith
  have : α + β + 1 ≠ 0 := by linarith
  field_simp
  ring

/-! ### Laws derived from the normal law -/

/-- **Definition (chi-squared distribution).** Let `k ≥ 1` be an integer. The chi-squared
distribution with `k` degrees of freedom is `Gamma(k/2, 1/2)`, the law with the density
`f(x) = 1 / (2^(k/2) Γ(k/2)) · x^(k/2 - 1) e^(-x/2)` for `x > 0`, and `f(x) = 0` for `x ≤ 0`.
We write `χ²(k)`. -/
@[book "def:cl-chi-squared"]
noncomputable def clChiSqPdf (k : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then 1 / (2 ^ ((k : ℝ) / 2) * Gamma (k / 2)) * x ^ ((k : ℝ) / 2 - 1) * exp (-x / 2)
  else 0

/-- **Definition (chi-squared distribution).** The law `χ²(k)`: the measure on `ℝ` with the
density `clChiSqPdf k`. -/
@[book "def:cl-chi-squared"]
noncomputable def clChiSqLaw (k : ℕ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (clChiSqPdf k x)

/-- The chi-squared density is the gamma density with the shape `k / 2` and the rate `1 / 2`. -/
theorem clChiSqPdf_eq (k : ℕ) : clChiSqPdf k = clGammaPdf (k / 2) (1 / 2) := by
  ext x
  rw [clChiSqPdf, clGammaPdf, div_rpow zero_le_one zero_le_two, one_rpow]
  split_ifs
  · rw [show -x / 2 = -(1 / 2 * x) by ring]
    ring
  · rfl

/-- The chi-squared law is `Gamma(k/2, 1/2)`, and so Mathlib's `gammaMeasure (k / 2) (1 / 2)`. -/
theorem clChiSqLaw_eq (k : ℕ) : clChiSqLaw k = gammaMeasure (k / 2) (1 / 2) := by
  rw [← clGammaLaw_eq, clChiSqLaw, clChiSqPdf_eq]
  rfl

/-- **Definition (Cauchy distribution).** Let `x₀ ∈ ℝ` and `γ > 0`. A random variable `X` has
the Cauchy distribution with the centre `x₀` and the scale `γ` if it has the density
`f(x) = γ / (π (γ² + (x - x₀)²))`. We write `X ∼ Cauchy(x₀, γ)`. The law `Cauchy(0, 1)` is the
standard Cauchy law. -/
@[book "def:cauchy-law"]
noncomputable def clCauchyPdf (x₀ γ x : ℝ) : ℝ :=
  γ / (π * (γ ^ 2 + (x - x₀) ^ 2))

/-- **Definition (Cauchy distribution).** The law `Cauchy(x₀, γ)`: the measure on `ℝ` with the
density `clCauchyPdf x₀ γ`. -/
@[book "def:cauchy-law"]
noncomputable def clCauchyLaw (x₀ γ : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (clCauchyPdf x₀ γ x)

/-- The Cauchy density of the book is Mathlib's `cauchyPDFReal`. -/
theorem clCauchyPdf_eq (x₀ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    clCauchyPdf x₀ γ = cauchyPDFReal x₀ γ.toNNReal := by
  ext x
  rw [clCauchyPdf, cauchyPDFReal_def, Real.coe_toNNReal _ hγ.le]
  have : 0 < γ ^ 2 + (x - x₀) ^ 2 := by positivity
  field_simp
  ring

/-- The Cauchy law of the book is Mathlib's `cauchyMeasure`. -/
theorem clCauchyLaw_eq (x₀ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    clCauchyLaw x₀ γ = cauchyMeasure x₀ γ.toNNReal := by
  rw [clCauchyLaw, clCauchyPdf_eq x₀ hγ,
    cauchyMeasure_of_scale_ne_zero _ (by simpa using hγ)]
  rfl

/-- The distribution function of `Cauchy(x₀, γ)` is `1/2 + arctan((x - x₀) / γ) / π`. -/
theorem cl_cdf_cauchy (x₀ : ℝ) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    cdf (clCauchyLaw x₀ γ) x = 1 / 2 + arctan ((x - x₀) / γ) / π := by
  have : IsProbabilityMeasure (clCauchyLaw x₀ γ) := by
    rw [clCauchyLaw_eq x₀ hγ]
    infer_instance
  have hint : Integrable (clCauchyPdf x₀ γ) := by
    rw [clCauchyPdf_eq x₀ hγ]
    exact integrable_cauchyPDFReal x₀
  have hnn : ∀ y, 0 ≤ clCauchyPdf x₀ γ y := fun y => by
    rw [clCauchyPdf]
    positivity
  rw [cdf_eq_real, clCauchyLaw, cl_withDensity_real_apply hnn hint measurableSet_Iic]
  have hlim : Tendsto (fun y => 1 / 2 + arctan ((y - x₀) / γ) / π) atBot (𝓝 0) := by
    have h1 : Tendsto (fun y => (y - x₀) / γ) atBot atBot :=
      (tendsto_atBot_add_const_right _ (-x₀) tendsto_id).atBot_div_const hγ
    have h2 := ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot).comp h1).div_const π
    have h3 := h2.const_add (1 / 2)
    have h4 : (1 : ℝ) / 2 + -(π / 2) / π = 0 := by
      rw [neg_div, div_right_comm, div_self pi_ne_zero]
      norm_num
    rw [h4] at h3
    exact h3
  have hderiv : ∀ y, HasDerivAt (fun y => 1 / 2 + arctan ((y - x₀) / γ) / π)
      (clCauchyPdf x₀ γ y) y := by
    intro y
    have h := ((((hasDerivAt_id y).sub_const x₀).div_const γ).arctan.div_const π).const_add (1 / 2)
    refine h.congr_deriv ?_
    rw [clCauchyPdf, id]
    have : 0 < γ ^ 2 + (y - x₀) ^ 2 := by positivity
    have : 0 < 1 + ((y - x₀) / γ) ^ 2 := by positivity
    field_simp
  rw [integral_Iic_of_hasDerivAt_of_tendsto (f := fun y => 1 / 2 + arctan ((y - x₀) / γ) / π)
    (by fun_prop) (fun y _ => hderiv y) hint.integrableOn hlim, sub_zero]

/-- The tangent function is measurable. -/
theorem cl_measurable_tan : Measurable tan := by
  have h : tan = fun x => sin x / cos x := funext tan_eq_sin_div_cos
  rw [h]
  fun_prop

/-- **Proposition (the lighthouse).** Let `Θ ∼ Unif(-π/2, π/2)`, `x₀ ∈ ℝ` and `γ > 0`. Then
`x₀ + γ tan Θ ∼ Cauchy(x₀, γ)`. The distribution function of `Cauchy(x₀, γ)` is
`F(x) = 1/2 + (1/π) arctan((x - x₀) / γ)`. -/
@[book "prop:cl-cauchy-tangent"]
theorem cl_cauchy_tangent {Θ : Ω → ℝ} (hΘ : HasLaw Θ (clUniformLaw (-(π / 2)) (π / 2)) P)
    (x₀ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasLaw (fun ω => x₀ + γ * tan (Θ ω)) (clCauchyLaw x₀ γ) P ∧
    ∀ x, cdf (clCauchyLaw x₀ γ) x = 1 / 2 + arctan ((x - x₀) / γ) / π := by
  refine ⟨?_, cl_cdf_cauchy x₀ hγ⟩
  have hab : -(π / 2) < π / 2 := by linarith [pi_pos]
  have := cl_isProbabilityMeasure_uniform hab
  have : IsProbabilityMeasure (clCauchyLaw x₀ γ) := by
    rw [clCauchyLaw_eq x₀ hγ]
    infer_instance
  have hg : Measurable fun θ : ℝ => x₀ + γ * tan θ := by
    have := cl_measurable_tan
    fun_prop
  have : IsProbabilityMeasure ((clUniformLaw (-(π / 2)) (π / 2)).map
      fun θ : ℝ => x₀ + γ * tan θ) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  refine HasLaw.comp (Y := fun θ : ℝ => x₀ + γ * tan θ) ⟨hg.aemeasurable, ?_⟩ hΘ
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply hg measurableSet_Iic, clUniformLaw_apply, ← ofReal_cdf,
    cl_cdf_cauchy x₀ hγ]
  set u := (x - x₀) / γ
  have hae : (fun θ : ℝ => x₀ + γ * tan θ) ⁻¹' Iic x ∩ Icc (-(π / 2)) (π / 2) =ᵐ[volume]
      (fun θ : ℝ => x₀ + γ * tan θ) ⁻¹' Iic x ∩ Ioo (-(π / 2)) (π / 2) :=
    EventuallyEqSet.inter (by rfl) Ioo_ae_eq_Icc.symm
  have hset : (fun θ : ℝ => x₀ + γ * tan θ) ⁻¹' Iic x ∩ Ioo (-(π / 2)) (π / 2) =
      Ioc (-(π / 2)) (arctan u) := by
    ext θ
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ioc]
    have hu : x₀ + γ * tan θ ≤ x ↔ tan θ ≤ u := by
      rw [le_div_iff₀ hγ]
      constructor <;> intro h <;> linarith
    rw [hu]
    constructor
    · rintro ⟨h, h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [← tan_arctan u] at h
      exact (strictMonoOn_tan.le_iff_le ⟨h1, h2⟩ (arctan_mem_Ioo u)).1 h
    · rintro ⟨h1, h2⟩
      have h3 : θ < π / 2 := h2.trans_lt (arctan_mem_Ioo u).2
      refine ⟨?_, h1, h3⟩
      rw [← tan_arctan u]
      exact (strictMonoOn_tan.le_iff_le ⟨h1, h3⟩ (arctan_mem_Ioo u)).2 h2
  rw [measure_congr hae, hset, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have := pi_pos
  field_simp
  ring

end Math3.P1
