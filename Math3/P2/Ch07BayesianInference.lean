/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.CondVar
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Math3.P2.Ch03PointEstimation
import Math3.P2.Ch04MaximumLikelihood

/-!
# P2 Chapter 7: Bayesian inference

This module states and proves results of Chapter 7 of the volume P2.

* Priors, the joint law, the marginal law and the posterior density.
* The posterior mean of the beta-binomial model as a weighted mean.
* Sequential updating of the posterior.
* Conjugate families, credible sets and highest posterior density sets.
* Loss, risk, posterior expected loss, Bayes risk and Bayes estimators.
* The posterior mean minimizes the posterior expected squared loss, and it is a Bayes estimator.
* The posterior predictive density, improper priors, the Jeffreys prior and the Bayes factor.
* The beta-binomial, gamma-Poisson and normal-normal posteriors, and the conjugate priors of
  exponential families.
* The rule of succession and the beta-binomial predictive law.
* The posterior median as the Bayes estimator for the absolute loss.
* The invariance of the Jeffreys prior, and the concentration of the beta posterior.

Not stated here: the normal-gamma posterior and the flat-prior `t` result.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P2

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section Posterior

variable {Θ 𝒳 : Type*} [MeasurableSpace Θ]

/-- Let `{f(x | θ) : θ ∈ Θ}` be a model with mass or density functions. A **prior
distribution** is a law on `Θ` with the mass or density function `π(θ)`. The pair of the prior
and the model defines a joint law of `(θ, X)` with the density `π(θ) f(x | θ)`.

In Lean: `π` is a density for the reference measure `ν` on `Θ` (the counting measure for a mass
function). -/
@[book "def:conj-prior"]
def ConjPrior (ν : Measure Θ) (π : Θ → ℝ) : Prop :=
  (∀ θ, 0 ≤ π θ) ∧ ∫ θ, π θ ∂ν = 1

/-- The joint density `π(θ) f(x | θ)` of `(θ, X)`. -/
@[book "def:conj-prior"]
def conjJoint (π : Θ → ℝ) (f : Θ → 𝒳 → ℝ) (θ : Θ) (x : 𝒳) : ℝ := π θ * f θ x

/-- The marginal density `m(x) = ∫ π(θ) f(x | θ) dθ` of the data. -/
def conjMarginal (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  ∫ θ, π θ * f θ x ∂ν

/-- The **posterior distribution** is the conditional law of `θ` given `X = x`. When
`m(x) > 0`, its density is `π(θ | x) = π(θ) f(x | θ) / m(x)`. -/
@[book "def:conj-posterior"]
def conjPosterior (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) (θ : Θ) : ℝ :=
  π θ * f θ x / conjMarginal ν π f x

/-- If `X` and `Y` are independent given `θ`, then `π(θ | x, y) ∝ π(θ | x) f(y | θ)`. So the
posterior after `y`, with the prior `π(· | x)`, is the posterior after `(x, y)` with the prior
`π`.

In Lean: the density `g` of `(X, Y)` factors at the data as `g(x, y | θ) = f(x | θ) h(y | θ)`,
and `m(x) ≠ 0`. -/
@[book "prop:conj-sequential"]
theorem conj_sequential {𝒴 : Type*} (ν : Measure Θ) (π : Θ → ℝ) {g : Θ → 𝒳 × 𝒴 → ℝ}
    {f : Θ → 𝒳 → ℝ} {h : Θ → 𝒴 → ℝ} {x : 𝒳} {y : 𝒴} (hg : ∀ θ, g θ (x, y) = f θ x * h θ y)
    (hm : conjMarginal ν π f x ≠ 0) (θ : Θ) :
    conjPosterior ν π g (x, y) θ = conjPosterior ν (conjPosterior ν π f x) h y θ := by
  have hI : conjMarginal ν (conjPosterior ν π f x) h y =
      conjMarginal ν π g (x, y) / conjMarginal ν π f x := by
    rw [conjMarginal, conjMarginal, ← integral_div]
    congr 1
    funext θ'
    rw [conjPosterior, hg]
    ring
  rw [conjPosterior, conjPosterior, hI, conjPosterior, hg, div_mul_eq_mul_div,
    div_div_div_cancel_right₀ hm]
  ring

/-- Let `𝒫` be a family of priors on `Θ` for the model `f(x | θ)`. The family is conjugate for
the model if, for every prior in `𝒫` and all data `x` with `m(x) > 0`, the posterior is again
in `𝒫`. A member of such a family is a **conjugate prior**.

In Lean: the family `𝒫` is the set `F` of prior densities. -/
@[book "def:conj-conjugate"]
def ConjConjugate (ν : Measure Θ) (F : Set (Θ → ℝ)) (f : Θ → 𝒳 → ℝ) : Prop :=
  ∀ π ∈ F, ∀ x, 0 < conjMarginal ν π f x → conjPosterior ν π f x ∈ F

/-- Let `0 < α < 1`. A set `C(x) ⊆ Θ` is a `1 - α` **credible interval** (or credible set) if
`P(θ ∈ C(x) | x) = ∫_{C(x)} π(θ | x) dθ ≥ 1 - α`.

In Lean: `post` is the posterior density `π(· | x)`. The equal-tailed interval is not
defined. -/
@[book "def:conj-credible"]
def ConjCredible (ν : Measure Θ) (post : Θ → ℝ) (C : Set Θ) (α : ℝ) : Prop :=
  1 - α ≤ ∫ θ in C, post θ ∂ν

/-- The level `c` of the highest posterior density set: the largest `c` with
`P(π(θ | x) ≥ c | x) ≥ 1 - α`. -/
def conjHpdLevel (ν : Measure Θ) (post : Θ → ℝ) (α : ℝ) : ℝ :=
  sSup {c | ConjCredible ν post {θ | c ≤ post θ} α}

/-- A `1 - α` **highest posterior density interval** (HPD set) is a set
`C = {θ : π(θ | x) ≥ c}`, where `c` is the largest number with `P(θ ∈ C | x) ≥ 1 - α`. -/
@[book "def:conj-hpd"]
def conjHpd (ν : Measure Θ) (post : Θ → ℝ) (α : ℝ) : Set Θ :=
  {θ | conjHpdLevel ν post α ≤ post θ}

/-- Let `Y` be a new observation, independent of `X` given `θ`, with the mass or density
function `g(y | θ)`. The **posterior predictive distribution** of `Y` has the mass or density
function `p(y | x) = ∫ g(y | θ) π(θ | x) dθ`.

In Lean: `post` is the posterior density `π(· | x)`. -/
@[book "def:conj-predictive"]
def conjPredictive {𝒴 : Type*} (ν : Measure Θ) (g : Θ → 𝒴 → ℝ) (post : Θ → ℝ) (y : 𝒴) : ℝ :=
  ∫ θ, g θ y * post θ ∂ν

/-- An **improper prior** is a function `π(θ) ≥ 0` with `∫ π(θ) dθ = ∞`. If
`∫ π(θ) f(x | θ) dθ < ∞`, the posterior `π(θ | x) ∝ π(θ) f(x | θ)` is a proper law, and we use
it as in the definition of the posterior.

In Lean: the posterior is `conjPosterior`, as for a proper prior. -/
@[book "def:conj-improper"]
def ConjImproper (ν : Measure Θ) (π : Θ → ℝ) : Prop :=
  (∀ θ, 0 ≤ π θ) ∧ ∫⁻ θ, ENNReal.ofReal (π θ) ∂ν = ∞

end Posterior

/-- In the beta-binomial model, the posterior mean is
`E(p | k) = (a + k)/(a + b + n) = w_n k/n + (1 - w_n) a/(a + b)`, `w_n = n/(a + b + n)`.

In Lean: the identity of the two forms of the posterior mean, for `a, b, n > 0`.

Partial: That `(a + k)/(a + b + n)` is the mean of the posterior law is left out. -/
@[book "prop:conj-posterior-mean-weights"]
theorem conj_posterior_mean_weights {a b n : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (k : ℝ) :
    (a + k) / (a + b + n) =
      n / (a + b + n) * (k / n) + (1 - n / (a + b + n)) * (a / (a + b)) := by
  have h1 : a + b + n ≠ 0 := by positivity
  have h2 : a + b ≠ 0 := by positivity
  field_simp
  ring

/-! ### Loss and risk -/

/-- The squared loss `(θ - a)²`. -/
@[book "def:conj-loss"]
def conjSqLoss (θ a : ℝ) : ℝ := (θ - a) ^ 2

/-- The absolute loss `|θ - a|`. -/
@[book "def:conj-loss"]
def conjAbsLoss (θ a : ℝ) : ℝ := |θ - a|

/-- A **loss function** is a function `L(θ, a) ≥ 0` that gives the cost of the estimate `a`
when the parameter is `θ`. For an estimator `δ`, the risk is `R(θ, δ) = E_θ L(θ, δ(X))`. -/
@[book "def:conj-loss"]
def conjRisk {Θ 𝒳 : Type*} [MeasurableSpace 𝒳] (P : PestModel Θ 𝒳) (L : Θ → ℝ → ℝ)
    (δ : 𝒳 → ℝ) (θ : Θ) : ℝ :=
  ∫ x, L θ (δ x) ∂P θ

/-- Given the data, the posterior expected loss of `a` is `ρ(a | x) = E(L(θ, a) | x)`.

In Lean: `post` is the posterior law. -/
@[book "def:conj-loss"]
def conjPostLoss {Θ : Type*} [MeasurableSpace Θ] (post : Measure Θ) (L : Θ → ℝ → ℝ) (a : ℝ) :
    ℝ :=
  ∫ θ, L θ a ∂post

/-- The **Bayes risk** of an estimator `δ` is `r(π, δ) = E L(θ, δ(X))`, where the mean is over
the joint law `J` of `(θ, X)`. -/
@[book "def:conj-bayes-estimator"]
def conjBayesRisk {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳] (J : Measure (Θ × 𝒳))
    (L : Θ → ℝ → ℝ) (δ : 𝒳 → ℝ) : ℝ :=
  ∫ p, L p.1 (δ p.2) ∂J

/-- An estimator that minimizes `r(π, δ)` over all estimators is a **Bayes estimator** for `π`
and `L`.

In Lean: over all estimators `δ'` with an integrable loss, so that the Bayes risk is finite. -/
@[book "def:conj-bayes-estimator"]
def IsConjBayes {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳] (J : Measure (Θ × 𝒳))
    (L : Θ → ℝ → ℝ) (δ : 𝒳 → ℝ) : Prop :=
  Integrable (fun p : Θ × 𝒳 => L p.1 (δ p.2)) J ∧
    ∀ δ' : 𝒳 → ℝ, Integrable (fun p : Θ × 𝒳 => L p.1 (δ' p.2)) J →
      conjBayesRisk J L δ ≤ conjBayesRisk J L δ'

/-- The posterior expected squared loss is the posterior variance plus the squared distance from
the posterior mean. -/
theorem conj_post_sq_loss (post : Measure ℝ) [IsProbabilityMeasure post] (h : MemLp id 2 post)
    (a : ℝ) :
    conjPostLoss post conjSqLoss a = variance id post + ((∫ θ, θ ∂post) - a) ^ 2 := by
  have h2 : Integrable (fun θ : ℝ => θ ^ 2) post := h.integrable_sq
  have h1 : Integrable (fun θ : ℝ => θ) post := h.integrable one_le_two
  have e : (fun θ : ℝ => conjSqLoss θ a) = fun θ => θ ^ 2 - 2 * a * θ + a ^ 2 := by
    funext θ
    rw [conjSqLoss]
    ring
  have h3 : Integrable (fun θ : ℝ => θ ^ 2 - 2 * a * θ) post := h2.sub (h1.const_mul _)
  rw [variance_eq_sub h, conjPostLoss, e, integral_add h3 (integrable_const _),
    integral_sub h2 (h1.const_mul _), integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul, Pi.pow_apply, id_eq]
  ring

/-- Let `E(θ²) < ∞`.

1. For each `x`, `ρ(a | x) = E((θ - a)² | x)` is smallest at `a = E(θ | x)`, and its least
value is the posterior variance.
2. The estimator `δ*(x) = E(θ | x)` is a Bayes estimator for the squared loss.

In Lean: part 1, for the posterior law `post`. Part 2 is `conj_posterior_mean_bayes`. -/
@[book "thm:conj-posterior-mean-optimal"]
theorem conj_posterior_mean_optimal (post : Measure ℝ) [IsProbabilityMeasure post]
    (h : MemLp id 2 post) (a : ℝ) :
    conjPostLoss post conjSqLoss (∫ θ, θ ∂post) ≤ conjPostLoss post conjSqLoss a ∧
      conjPostLoss post conjSqLoss (∫ θ, θ ∂post) = variance id post := by
  rw [conj_post_sq_loss post h, conj_post_sq_loss post h, sub_self]
  exact ⟨by nlinarith [sq_nonneg ((∫ θ, θ ∂post) - a)], by ring⟩

/-- Let `E(θ²) < ∞`. The estimator `δ*(x) = E(θ | x)` is a Bayes estimator for the squared loss.

In Lean: part 2 of the theorem. The marginal law of `x` is `M`, the posterior laws are a kernel
`post`, and the joint law of `(θ, x)` is the law that these two give. -/
@[book "thm:conj-posterior-mean-optimal"]
theorem conj_posterior_mean_bayes {𝒳 : Type*} [MeasurableSpace 𝒳] (M : Measure 𝒳)
    [IsProbabilityMeasure M] (post : Kernel 𝒳 ℝ) [IsMarkovKernel post]
    (hint : Integrable (fun p : ℝ × 𝒳 => p.1 ^ 2) ((M ⊗ₘ post).map Prod.swap)) :
    IsConjBayes ((M ⊗ₘ post).map Prod.swap) conjSqLoss fun x => ∫ θ, θ ∂post x := by
  have hmap : ∀ g : ℝ × 𝒳 → ℝ, (Integrable g ((M ⊗ₘ post).map Prod.swap) ↔
      Integrable (fun p : 𝒳 × ℝ => g (p.2, p.1)) (M ⊗ₘ post)) := fun g =>
    integrable_map_equiv (MeasurableEquiv.prodComm (α := 𝒳) (β := ℝ)) g
  have hmapI : ∀ g : ℝ × 𝒳 → ℝ, ∫ p, g p ∂((M ⊗ₘ post).map Prod.swap) =
      ∫ p, g (p.2, p.1) ∂(M ⊗ₘ post) := fun g =>
    integral_map_equiv (MeasurableEquiv.prodComm (α := 𝒳) (β := ℝ)) g
  have h1 : Integrable (fun p : 𝒳 × ℝ => p.2 ^ 2) (M ⊗ₘ post) := (hmap _).1 hint
  have h2 := (Measure.integrable_compProd_iff h1.aestronglyMeasurable).1 h1
  have hae : ∀ᵐ x ∂M, MemLp id 2 (post x) := h2.1.mono fun x hx =>
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 hx
  have hδ : Measurable fun x => ∫ θ, θ ∂post x :=
    (stronglyMeasurable_id.integral_kernel (κ := post)).measurable
  have e : ∀ θ a : ℝ, ‖conjSqLoss θ a‖ = conjSqLoss θ a := fun θ a =>
    Real.norm_of_nonneg (sq_nonneg _)
  have hmeas : Measurable fun p : 𝒳 × ℝ => conjSqLoss p.2 (∫ θ, θ ∂post p.1) := by
    unfold conjSqLoss
    exact (measurable_snd.sub (hδ.comp measurable_fst)).pow_const 2
  have hsq : ∀ x, MemLp id 2 (post x) →
      Integrable (fun θ => conjSqLoss θ (∫ θ', θ' ∂post x)) (post x) := by
    intro x hx
    have h4 : MemLp (fun θ : ℝ => θ - ∫ θ', θ' ∂post x) 2 (post x) :=
      hx.sub (memLp_const (∫ θ', θ' ∂post x))
    exact h4.integrable_sq
  have hsm : AEStronglyMeasurable
      (fun x => ∫ θ, ‖conjSqLoss θ (∫ θ', θ' ∂post x)‖ ∂post x) M := by
    have h5 : StronglyMeasurable
        (Function.uncurry fun (x : 𝒳) (θ : ℝ) => ‖conjSqLoss θ (∫ θ', θ' ∂post x)‖) :=
      hmeas.norm.stronglyMeasurable
    exact (h5.integral_kernel_prod_right (κ := post)).aestronglyMeasurable
  have hle : ∀ x, MemLp id 2 (post x) →
      ‖∫ θ, ‖conjSqLoss θ (∫ θ', θ' ∂post x)‖ ∂post x‖ ≤ ∫ θ, ‖θ ^ 2‖ ∂post x := by
    intro x hx
    have h0 := (conj_posterior_mean_optimal (post x) hx 0).1
    rw [Real.norm_of_nonneg (integral_nonneg fun θ => norm_nonneg _)]
    have e1 : (fun θ : ℝ => ‖conjSqLoss θ (∫ θ', θ' ∂post x)‖) =
        fun θ => conjSqLoss θ (∫ θ', θ' ∂post x) := funext fun θ => e _ _
    have e2 : (fun θ : ℝ => ‖θ ^ 2‖) = fun θ => conjSqLoss θ 0 := funext fun θ => by
      rw [Real.norm_of_nonneg (sq_nonneg _), conjSqLoss, sub_zero]
    rw [e1, e2]
    exact h0
  have hδi : Integrable (fun p : 𝒳 × ℝ => conjSqLoss p.2 (∫ θ, θ ∂post p.1)) (M ⊗ₘ post) :=
    (Measure.integrable_compProd_iff hmeas.aestronglyMeasurable).2
      ⟨hae.mono hsq, Integrable.mono' h2.2 hsm (hae.mono hle)⟩
  refine ⟨(hmap _).2 hδi, fun δ' hδ' => ?_⟩
  have h3 := (hmap _).1 hδ'
  rw [conjBayesRisk, conjBayesRisk, hmapI, hmapI, Measure.integral_compProd hδi,
    Measure.integral_compProd h3]
  refine integral_mono_ae ?_ ?_
    (hae.mono fun x hx => (conj_posterior_mean_optimal (post x) hx (δ' x)).1)
  · simpa only [e] using ((Measure.integrable_compProd_iff hδi.1).1 hδi).2
  · simpa only [e] using ((Measure.integrable_compProd_iff h3.1).1 h3).2

/-! ### Priors without information and model choice -/

/-- For a model with one real parameter and the Fisher information `I(θ)`, the **Jeffreys
prior** is `π_J(θ) ∝ √I(θ)`.

In Lean: the function `√I(θ)`. -/
@[book "def:conj-jeffreys"]
def conjJeffreys {𝒳 : Type*} [MeasurableSpace 𝒳] (P : ℝ → Measure 𝒳) (f : ℝ → 𝒳 → ℝ)
    (θ : ℝ) : ℝ :=
  √(mleFisher P f θ)

/-- Let `m_0(x)` and `m_1(x)` be the marginal densities of the data under the models `M_0` and
`M_1`. The **Bayes factor** of `M_0` against `M_1` is `B_01(x) = m_0(x)/m_1(x)`. -/
@[book "def:conj-bayes-factor"]
def conjBayesFactor {𝒳 : Type*} (m₀ m₁ : 𝒳 → ℝ) (x : 𝒳) : ℝ := m₀ x / m₁ x

section

open scoped NNReal

/-! ### The laws of a posterior in a conjugate family -/

section ConjugatePosteriors

/-- If `π(θ) f(x | θ) = c g(θ)` for each `θ`, with `c ≠ 0` and `∫ g = 1`, then the posterior
density is `g`. -/
theorem conj_posterior_of_kernel {Θ 𝒳 : Type*} [MeasurableSpace Θ] (ν : Measure Θ) {π : Θ → ℝ}
    {f : Θ → 𝒳 → ℝ} {x : 𝒳} {g : Θ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ θ, π θ * f θ x = c * g θ) (hg : ∫ θ, g θ ∂ν = 1) : conjPosterior ν π f x = g := by
  funext θ
  have hm : conjMarginal ν π f x = c := by
    simp only [conjMarginal, h, integral_const_mul, hg, mul_one]
  rw [conjPosterior, hm, h, mul_div_cancel_left₀ _ hc]

theorem conj_beta_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ) : 0 ≤ betaPDFReal a b p := by
  by_cases h : 0 < p ∧ p < 1
  · exact (betaPDFReal_pos h.1 h.2 ha hb).le
  · simp [betaPDFReal, h]

theorem conj_beta_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∫ p, betaPDFReal a b p = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (conj_beta_nonneg ha hb))
    (measurable_betaPDFReal a b).aestronglyMeasurable]
  change (∫⁻ p, betaPDF a b p).toReal = 1
  rw [lintegral_betaPDF_eq_one ha hb, ENNReal.toReal_one]

theorem conj_beta_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (betaPDFReal a b) := by
  by_contra h
  have h1 := conj_beta_integral ha hb
  rw [integral_undef h] at h1
  exact zero_ne_one h1

theorem conj_gamma_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ p, gammaPDFReal a r p = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gammaPDFReal_nonneg ha hr))
    (measurable_gammaPDFReal a r).aestronglyMeasurable]
  change (∫⁻ p, gammaPDF a r p).toReal = 1
  rw [lintegral_gammaPDF_eq_one ha hr, ENNReal.toReal_one]

/-- A beta density times `p^j (1 - p)^m` is a multiple of a beta density. -/
theorem conj_beta_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j m : ℕ) (p : ℝ) :
    p ^ j * (1 - p) ^ m * betaPDFReal a b p =
      beta (a + j) (b + m) / beta a b * betaPDFReal (a + j) (b + m) p := by
  by_cases h : 0 < p ∧ p < 1
  · have h1 : (beta a b) ≠ 0 := (beta_pos ha hb).ne'
    have h2 : (beta (a + j) (b + m)) ≠ 0 :=
      (beta_pos (add_pos_of_pos_of_nonneg ha j.cast_nonneg)
        (add_pos_of_pos_of_nonneg hb m.cast_nonneg)).ne'
    have e1 : p ^ (a + j - 1) = p ^ (a - 1) * p ^ j := by
      rw [← Real.rpow_add_natCast h.1.ne']
      ring_nf
    have e2 : (1 - p) ^ (b + m - 1) = (1 - p) ^ (b - 1) * (1 - p) ^ m := by
      rw [← Real.rpow_add_natCast (sub_pos.2 h.2).ne']
      ring_nf
    simp only [betaPDFReal, h, and_self, ite_true, e1, e2]
    field_simp
  · simp [betaPDFReal, h]

theorem conj_beta_moment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j m : ℕ) :
    Integrable (fun p => p ^ j * (1 - p) ^ m * betaPDFReal a b p) ∧
      ∫ p, p ^ j * (1 - p) ^ m * betaPDFReal a b p = beta (a + j) (b + m) / beta a b := by
  have h1 : 0 < a + j := add_pos_of_pos_of_nonneg ha j.cast_nonneg
  have h2 : 0 < b + m := add_pos_of_pos_of_nonneg hb m.cast_nonneg
  simp only [conj_beta_mul ha hb, integral_const_mul, conj_beta_integral h1 h2, mul_one, and_true]
  exact (conj_beta_integrable h1 h2).const_mul _

theorem conj_beta_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    beta (a + 1) b / beta a b = a / (a + b) := by
  have h1 := (Real.Gamma_pos_of_pos ha).ne'
  have h2 := (Real.Gamma_pos_of_pos hb).ne'
  have h3 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have h4 : a + b ≠ 0 := (add_pos ha hb).ne'
  rw [beta, beta, show a + 1 + b = a + b + 1 by ring, Real.Gamma_add_one ha.ne',
    Real.Gamma_add_one h4]
  field_simp

/-- The mean of a beta law. -/
theorem conj_beta_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun p => p * betaPDFReal a b p) ∧ ∫ p, p * betaPDFReal a b p = a / (a + b) := by
  have h := conj_beta_moment ha hb 1 0
  simp only [pow_one, pow_zero, mul_one, Nat.cast_one, Nat.cast_zero, add_zero] at h
  rwa [conj_beta_ratio ha hb] at h

/-- The second moment of a beta law. -/
theorem conj_beta_second {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun p => p ^ 2 * betaPDFReal a b p) ∧
      ∫ p, p ^ 2 * betaPDFReal a b p = a / (a + b) * ((a + 1) / (a + b + 1)) := by
  have h := conj_beta_moment ha hb 2 0
  simp only [pow_zero, mul_one, Nat.cast_ofNat, Nat.cast_zero, add_zero] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have h1 := conj_beta_ratio (add_pos ha one_pos) hb
  have h2 := (beta_pos (add_pos ha one_pos) hb).ne'
  rw [show a + 2 = a + 1 + 1 by ring, ← conj_beta_ratio ha hb, show a + b + 1 = a + 1 + b by ring,
    ← h1, mul_comm, div_mul_div_cancel₀ h2]

/-- The mass function `C(n, k) p^k (1 - p)^(n - k)` of the binomial law. -/
def conjBinomMass (n : ℕ) (p : ℝ) (k : ℕ) : ℝ := n.choose k * p ^ k * (1 - p) ^ (n - k)

/-- Let `p ∼ Beta(a, b)`, and let `K` given `p` have the law `Bin(n, p)`. Given `K = k`, the
posterior law of `p` is `Beta(a + k, b + n - k)`. The same holds for `n` independent
Bernoulli(`p`) trials with `k` successes, in any order.

In Lean: the first two sentences, in the densities `betaPDFReal` of Mathlib. The theorem
`conj_beta_bernoulli` is the last sentence. -/
@[book "thm:conj-beta-binomial"]
theorem conj_beta_binomial {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n k : ℕ} (hk : k ≤ n) :
    conjPosterior volume (betaPDFReal a b) (conjBinomMass n) k =
      betaPDFReal (a + k) (b + n - k) := by
  have h1 : 0 < a + k := add_pos_of_pos_of_nonneg ha k.cast_nonneg
  have h2 : 0 < b + (n - k : ℕ) := add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg _)
  have e : b + n - k = b + (n - k : ℕ) := by
    rw [Nat.cast_sub hk]
    ring
  have hc : (n.choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk).ne'
  rw [e]
  refine conj_posterior_of_kernel volume
    (c := n.choose k * (beta (a + k) (b + (n - k : ℕ)) / beta a b))
    (mul_ne_zero hc (div_pos (beta_pos h1 h2) (beta_pos ha hb)).ne') (fun p => ?_)
    (conj_beta_integral h1 h2)
  rw [mul_assoc, ← conj_beta_mul ha hb, conjBinomMass]
  ring

/-- The density of `n` Bernoulli(`p`) trials with the results `x`. -/
def conjTrials (n : ℕ) (p : ℝ) (x : Fin n → Bool) : ℝ := ∏ i, if x i then p else 1 - p

theorem conj_trials_eq {n : ℕ} (p : ℝ) (x : Fin n → Bool) :
    conjTrials n p x = p ^ (Finset.univ.filter fun i => x i = true).card *
      (1 - p) ^ (n - (Finset.univ.filter fun i => x i = true).card) := by
  have h : (Finset.univ.filter fun i => x i = true).card +
      (Finset.univ.filter fun i => ¬x i = true).card = n := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    calc _ = ∑ _i : Fin n, 1 := Finset.sum_congr rfl fun i _ => by cases x i <;> rfl
      _ = n := by simp
  rw [conjTrials, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  omega

/-- The posterior law of `p` after `n` Bernoulli(`p`) trials with `k` successes, in any order, is
`Beta(a + k, b + n - k)`. -/
@[book "thm:conj-beta-binomial"]
theorem conj_beta_bernoulli {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n k : ℕ} (x : Fin n → Bool)
    (hx : (Finset.univ.filter fun i => x i = true).card = k) :
    conjPosterior volume (betaPDFReal a b) (conjTrials n) x =
      betaPDFReal (a + k) (b + n - k) := by
  have hk : k ≤ n := by
    rw [← hx]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have h1 : 0 < a + k := add_pos_of_pos_of_nonneg ha k.cast_nonneg
  have h2 : 0 < b + (n - k : ℕ) := add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg _)
  have e : b + n - k = b + (n - k : ℕ) := by
    rw [Nat.cast_sub hk]
    ring
  rw [e]
  refine conj_posterior_of_kernel volume (c := beta (a + k) (b + (n - k : ℕ)) / beta a b)
    (div_pos (beta_pos h1 h2) (beta_pos ha hb)).ne' (fun p => ?_) (conj_beta_integral h1 h2)
  rw [← conj_beta_mul ha hb, conj_trials_eq, hx, mul_comm]

/-- With the uniform prior, after `k` successes in `n` independent trials, the probability that
trial `n + 1` succeeds is `(k + 1)/(n + 2)`.

In Lean: the prior is the density `1` on `(0, 1)`, the data are the results `x` of the trials,
and the probability is the posterior predictive mass at "success". -/
@[book "prop:conj-rule-of-succession"]
theorem conj_rule_of_succession {n k : ℕ} (x : Fin n → Bool)
    (hx : (Finset.univ.filter fun i => x i = true).card = k) :
    conjPredictive volume (fun p (y : Bool) => if y then p else 1 - p)
      (conjPosterior volume ((Set.Ioo (0 : ℝ) 1).indicator 1) (conjTrials n) x) true =
      ((k : ℝ) + 1) / (n + 2) := by
  have hk : k ≤ n := by
    rw [← hx]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have h0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hu : (Set.Ioo (0 : ℝ) 1).indicator 1 = betaPDFReal 1 1 := by
    funext p
    have hB : beta 1 1 = 1 := by
      rw [beta, Real.Gamma_one, one_add_one_eq_two, Real.Gamma_two]
      norm_num
    by_cases h : 0 < p ∧ p < 1
    · rw [Set.indicator_of_mem (show p ∈ Set.Ioo (0 : ℝ) 1 from h)]
      simp [betaPDFReal, h, hB]
    · rw [Set.indicator_of_notMem (show p ∉ Set.Ioo (0 : ℝ) 1 from h)]
      simp [betaPDFReal, h]
  rw [hu, conj_beta_bernoulli one_pos one_pos x hx]
  have h := (conj_beta_mean (a := 1 + k) (b := 1 + n - k) (by linarith) (by linarith)).2
  simp only [conjPredictive, ite_true]
  rw [h]
  congr 1 <;> ring

/-- The mass function `C(m, j) B(a + j, b + m - j)/B(a, b)` of the beta-binomial law
`BetaBin(m, a, b)`. -/
def conjBetaBin (m : ℕ) (a b : ℝ) (j : ℕ) : ℝ :=
  m.choose j * (beta (a + j) (b + (m - j : ℕ)) / beta a b)

theorem conj_predictive_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m j : ℕ) :
    Integrable (fun p => conjBinomMass m p j * betaPDFReal a b p) ∧
      conjPredictive volume (conjBinomMass m) (betaPDFReal a b) j = conjBetaBin m a b j := by
  have h := conj_beta_moment ha hb j (m - j)
  have e : (fun p => conjBinomMass m p j * betaPDFReal a b p) =
      fun p => (m.choose j : ℝ) * (p ^ j * (1 - p) ^ (m - j) * betaPDFReal a b p) := by
    funext p
    rw [conjBinomMass]
    ring
  rw [conjPredictive, e, integral_const_mul, h.2, conjBetaBin]
  exact ⟨h.1.const_mul _, rfl⟩

theorem conj_binom_mean (m : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (m + 1), (j : ℝ) * conjBinomMass m p j = m * p := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul ℝ m)
  simpa [Polynomial.eval_finsetSum, bernsteinPolynomial, conjBinomMass, nsmul_eq_mul] using h

theorem conj_binom_sum (m : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (m + 1), conjBinomMass m p j = 1 := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum ℝ m)
  simpa [Polynomial.eval_finsetSum, bernsteinPolynomial, conjBinomMass] using h

theorem conj_binom_variance (m : ℕ) (p u : ℝ) :
    ∑ j ∈ Finset.range (m + 1), ((j : ℝ) - u) ^ 2 * conjBinomMass m p j =
      m * p * (1 - p) + (m * p - u) ^ 2 := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.variance ℝ m)
  have h1 : ∑ j ∈ Finset.range (m + 1), (m * p - (j : ℝ)) ^ 2 * conjBinomMass m p j =
      m * p * (1 - p) := by
    simpa [Polynomial.eval_finsetSum, bernsteinPolynomial, conjBinomMass, nsmul_eq_mul] using h
  have e : ∀ j : ℕ, ((j : ℝ) - u) ^ 2 * conjBinomMass m p j =
      (m * p - (j : ℝ)) ^ 2 * conjBinomMass m p j +
        2 * (m * p - u) * ((j : ℝ) * conjBinomMass m p j) +
        (u ^ 2 - (m * p) ^ 2) * conjBinomMass m p j := fun j => by ring
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1,
    conj_binom_mean, conj_binom_sum]
  ring

/-- Let the posterior be `Beta(a, b)`, and let `Y` given `p` have the law `Bin(m, p)`. Then for
`j = 0, ..., m`, `P(Y = j | x) = C(m, j) B(a + j, b + m - j)/B(a, b)`. This is the
**beta-binomial distribution** `BetaBin(m, a, b)`. Its mean is `ma/(a + b)`, and its variance is
`m (ab/(a + b)²) (a + b + m)/(a + b + 1)`.

In Lean: `conjBetaBin m a b` is the mass function, and the mean and the variance are the sums
over `j = 0, ..., m`. -/
@[book "prop:conj-beta-binomial-predictive"]
theorem conj_beta_binomial_predictive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    (∀ j, conjPredictive volume (conjBinomMass m) (betaPDFReal a b) j = conjBetaBin m a b j) ∧
      ∑ j ∈ Finset.range (m + 1), (j : ℝ) * conjBetaBin m a b j = m * a / (a + b) ∧
      ∑ j ∈ Finset.range (m + 1), ((j : ℝ) - m * a / (a + b)) ^ 2 * conjBetaBin m a b j =
        m * (a * b / (a + b) ^ 2) * ((a + b + m) / (a + b + 1)) := by
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hab1 : a + b + 1 ≠ 0 := (add_pos (add_pos ha hb) one_pos).ne'
  have key : ∀ w : ℕ → ℝ, ∑ j ∈ Finset.range (m + 1), w j * conjBetaBin m a b j =
      ∫ p, (∑ j ∈ Finset.range (m + 1), w j * conjBinomMass m p j) * betaPDFReal a b p := by
    intro w
    simp only [Finset.sum_mul]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← (conj_predictive_eq ha hb m j).2, conjPredictive, ← integral_const_mul]
      congr 1
      funext p
      ring
    · intro j _
      refine ((conj_predictive_eq ha hb m j).1.const_mul (w j)).congr (ae_of_all _ fun p => ?_)
      ring
  obtain ⟨i1, m1⟩ := conj_beta_mean ha hb
  obtain ⟨i2, m2⟩ := conj_beta_second ha hb
  have i0 := conj_beta_integrable ha hb
  have m0 := conj_beta_integral ha hb
  refine ⟨fun j => (conj_predictive_eq ha hb m j).2, ?_, ?_⟩
  · rw [key]
    simp only [conj_binom_mean, mul_assoc]
    rw [integral_const_mul, m1, mul_div_assoc]
  · rw [key fun j => ((j : ℝ) - m * a / (a + b)) ^ 2]
    simp only [conj_binom_variance]
    set u : ℝ := m * a / (a + b) with hu
    have e : (fun p => (m * p * (1 - p) + (m * p - u) ^ 2) * betaPDFReal a b p) =
        fun p => ((m : ℝ) ^ 2 - m) * (p ^ 2 * betaPDFReal a b p) +
          (m - 2 * m * u) * (p * betaPDFReal a b p) + u ^ 2 * betaPDFReal a b p := by
      funext p
      ring
    have j2 : Integrable fun p => ((m : ℝ) ^ 2 - m) * (p ^ 2 * betaPDFReal a b p) :=
      i2.const_mul _
    have j1 : Integrable fun p => (m - 2 * m * u) * (p * betaPDFReal a b p) := i1.const_mul _
    have j0 : Integrable fun p => u ^ 2 * betaPDFReal a b p := i0.const_mul _
    have j3 : Integrable fun p => ((m : ℝ) ^ 2 - m) * (p ^ 2 * betaPDFReal a b p) +
        (m - 2 * m * u) * (p * betaPDFReal a b p) := j2.add j1
    rw [e, integral_add j3 j0, integral_add j2 j1, integral_const_mul, integral_const_mul,
      integral_const_mul, m0, m1, m2, hu]
    field_simp
    ring

/-- A gamma density times `t^s e^(-c t)` is a multiple of a gamma density. -/
theorem conj_gamma_mul {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (s : ℕ) (t : ℝ) :
    gammaPDFReal a b t * (t ^ s * Real.exp (-(c * t))) =
      b ^ a / Real.Gamma a * (Real.Gamma (a + s) / (b + c) ^ (a + s)) *
        gammaPDFReal (a + s) (b + c) t := by
  by_cases ht : 0 ≤ t
  · have h1 : Real.Gamma (a + s) ≠ 0 :=
      (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg ha s.cast_nonneg)).ne'
    have h2 : (b + c) ^ (a + s) ≠ 0 :=
      (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg hb hc) _).ne'
    have e1 : t ^ (a + s - 1) = t ^ (a - 1) * t ^ s := by
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · simp
      · have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
        rw [← Real.rpow_add_natCast' ht (by linarith)]
        ring_nf
    have e2 : Real.exp (-((b + c) * t)) = Real.exp (-(b * t)) * Real.exp (-(c * t)) := by
      rw [← Real.exp_add]
      ring_nf
    simp only [gammaPDFReal, ht, ite_true, e1, e2]
    field_simp
  · simp [gammaPDFReal, ht]

theorem conj_gamma_const_ne {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (s : ℕ) :
    b ^ a / Real.Gamma a * (Real.Gamma (a + s) / (b + c) ^ (a + s)) ≠ 0 := by
  have h1 := Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg ha s.cast_nonneg)
  have h2 := Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg hb hc) (a + s)
  have h3 := Real.Gamma_pos_of_pos ha
  have h4 := Real.rpow_pos_of_pos hb a
  positivity

/-- Let `λ ∼ Gamma(a, b)` with the shape `a` and the rate `b`, and let `x_1, ..., x_n` be
independent given `λ`, with the sum `s = ∑ x_i`.

1. If `X_i ∼ Poisson(λ)`, the posterior is `Gamma(a + s, b + n)`.
2. If `X_i ∼ Exp(λ)`, the posterior is `Gamma(a + n, b + s)`.

In Lean: part 1, with the mass function `e^(-λ) λ^k/k!`, in the densities `gammaPDFReal` of
Mathlib. The theorem `conj_gamma_exponential` is part 2. -/
@[book "prop:conj-gamma-poisson"]
theorem conj_gamma_poisson {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (x : Fin n → ℕ) :
    conjPosterior volume (gammaPDFReal a b)
      (fun l (x : Fin n → ℕ) => ∏ i, Real.exp (-l) * l ^ x i / (x i).factorial) x =
      gammaPDFReal (a + (∑ i, x i : ℕ)) (b + n) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hf : ∏ i, ((x i).factorial : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (x i).factorial_ne_zero
  refine conj_posterior_of_kernel volume
    (mul_ne_zero (inv_ne_zero hf) (conj_gamma_const_ne ha hb hn (∑ i, x i))) (fun l => ?_)
    (conj_gamma_integral (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _))
      (add_pos_of_pos_of_nonneg hb hn))
  rw [mul_assoc, ← conj_gamma_mul ha hb hn, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul,
    Finset.prod_pow_eq_pow_sum, mul_neg]
  field_simp

/-- For data `x_i ≥ 0` with the law `Exp(λ)` given `λ`, and the prior `Gamma(a, b)`, the posterior
is `Gamma(a + n, b + s)`, with `s = ∑ x_i`. -/
@[book "prop:conj-gamma-poisson"]
theorem conj_gamma_exponential {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    conjPosterior volume (gammaPDFReal a b)
      (fun l (x : Fin n → ℝ) => ∏ i, exponentialPDFReal l (x i)) x =
      gammaPDFReal (a + n) (b + ∑ i, x i) := by
  have hs : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  refine conj_posterior_of_kernel volume (conj_gamma_const_ne ha hb hs n) (fun l => ?_)
    (conj_gamma_integral (add_pos_of_pos_of_nonneg ha n.cast_nonneg)
      (add_pos_of_pos_of_nonneg hb hs))
  have e : ∀ i, exponentialPDFReal l (x i) = l * Real.exp (-(x i * l)) := by
    intro i
    simp [exponentialPDFReal, gammaPDFReal, hx i, mul_comm l]
  simp only [e]
  rw [← conj_gamma_mul ha hb hs, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib, Finset.sum_mul]

/-- Let `μ ∼ N(μ_0, τ_0²)`, and let `X_1, ..., X_n` be independent `N(μ, σ²)` given `μ`, with a
known `σ²`. Given the data, `μ ∼ N(μ_n, τ_n²)`, where `1/τ_n² = 1/τ_0² + n/σ²` and
`μ_n = τ_n² (μ_0/τ_0² + n x̄/σ²)`.

In Lean: `v₀`, `v` and `w` are the variances `τ_0²`, `σ²` and `τ_n²`, with `v₀, v > 0`. -/
@[book "thm:conj-normal-normal"]
theorem conj_normal_normal (μ₀ : ℝ) {v₀ v w : ℝ≥0} (hv₀ : v₀ ≠ 0) (hv : v ≠ 0) {n : ℕ}
    (hw : 1 / (w : ℝ) = 1 / v₀ + n / v) (x : Fin n → ℝ) :
    conjPosterior volume (gaussianPDFReal μ₀ v₀)
      (fun m (x : Fin n → ℝ) => ∏ i, gaussianPDFReal m v (x i)) x =
      gaussianPDFReal (w * (μ₀ / v₀ + n * descMean x / v)) w := by
  have hv0' : (0 : ℝ) < v₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv₀)
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hw0 : (0 : ℝ) < w := by
    have : 0 < 1 / (w : ℝ) := by
      rw [hw]
      positivity
    exact one_div_pos.1 this
  have hwn : w ≠ 0 := (NNReal.coe_pos.1 hw0).ne'
  have hS : n * descMean x = ∑ i, x i := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [descMean]
      field_simp
  rw [hS]
  set S := ∑ i, x i with hSdef
  set Q := ∑ i, x i ^ 2 with hQ
  set m : ℝ := w * (μ₀ / v₀ + S / v) with hm
  have hmw : m * (1 / (w : ℝ)) = μ₀ / v₀ + S / v := by
    rw [hm]
    field_simp
  refine conj_posterior_of_kernel volume
    (c := (√(2 * Real.pi * v₀))⁻¹ * (√(2 * Real.pi * v))⁻¹ ^ n * √(2 * Real.pi * w) *
      Real.exp (-(μ₀ ^ 2 / v₀ + Q / v - m ^ 2 * (1 / w)) / 2)) (by positivity) (fun t => ?_)
    (integral_gaussianPDFReal_eq_one m hwn)
  have hsw : √(2 * Real.pi * w) ≠ 0 := by positivity
  simp only [gaussianPDFReal]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have hsum : ∑ i, -(x i - t) ^ 2 / (2 * (v : ℝ)) = -(Q - 2 * t * S + n * t ^ 2) / (2 * v) := by
    have e1 : ∀ i, -(x i - t) ^ 2 / (2 * (v : ℝ)) =
        -(1 / (2 * v)) * x i ^ 2 + t / v * x i - t ^ 2 / (2 * v) := by
      intro i
      field_simp
      ring
    simp only [e1]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hSdef, ← hQ]
    field_simp
    ring
  have hexp : -(t - μ₀) ^ 2 / (2 * (v₀ : ℝ)) + -(Q - 2 * t * S + n * t ^ 2) / (2 * v) =
      -(μ₀ ^ 2 / v₀ + Q / v - m ^ 2 * (1 / w)) / 2 + -(t - m) ^ 2 / (2 * w) := by
    have a1 : -(t - μ₀) ^ 2 / (2 * (v₀ : ℝ)) + -(Q - 2 * t * S + n * t ^ 2) / (2 * v) =
        -(t ^ 2 * (1 / v₀ + n / v) - 2 * t * (μ₀ / v₀ + S / v) + μ₀ ^ 2 / v₀ + Q / v) / 2 := by
      field_simp
      ring
    have a2 : -(t - m) ^ 2 / (2 * (w : ℝ)) =
        -(t ^ 2 * (1 / w) - 2 * t * (m * (1 / w)) + m ^ 2 * (1 / w)) / 2 := by
      field_simp
      ring
    rw [a1, a2, ← hw, ← hmw]
    ring
  rw [hsum]
  calc _ = (√(2 * Real.pi * v₀))⁻¹ * (√(2 * Real.pi * v))⁻¹ ^ n *
        (Real.exp (-(t - μ₀) ^ 2 / (2 * (v₀ : ℝ))) *
          Real.exp (-(Q - 2 * t * S + n * t ^ 2) / (2 * v))) := by ring
    _ = (√(2 * Real.pi * v₀))⁻¹ * (√(2 * Real.pi * v))⁻¹ ^ n *
        (Real.exp (-(μ₀ ^ 2 / v₀ + Q / v - m ^ 2 * (1 / w)) / 2) *
          Real.exp (-(t - m) ^ 2 / (2 * w))) := by
        rw [← Real.exp_add, ← Real.exp_add, hexp]
    _ = _ := by
        field_simp

/-- The function `exp(η · ν - n_0 A(η))`. -/
def conjExpKernel {k : ℕ} (A : (Fin k → ℝ) → ℝ) (ν : Fin k → ℝ) (n₀ : ℝ) (η : Fin k → ℝ) : ℝ :=
  Real.exp (∑ j, η j * ν j - n₀ * A η)

/-- The density `π(η | ν, n_0) = exp(η · ν - n_0 A(η))/c(ν, n_0)`. -/
def conjExpPrior {k : ℕ} (κ : Measure (Fin k → ℝ)) (A : (Fin k → ℝ) → ℝ) (ν : Fin k → ℝ)
    (n₀ : ℝ) (η : Fin k → ℝ) : ℝ :=
  conjExpKernel A ν n₀ η / ∫ η, conjExpKernel A ν n₀ η ∂κ

/-- For `ν ∈ ℝ^k` and `n_0 > 0` with `c(ν, n_0) = ∫ exp(η · ν - n_0 A(η)) dη < ∞`, let
`π(η | ν, n_0) = exp(η · ν - n_0 A(η))/c(ν, n_0)`. Given independent `x_1, ..., x_n` from the
model, the posterior is `π(η | ν + ∑ T(x_i), n_0 + n)`. So this family is conjugate.

In Lean: the model has the densities `h(x) exp(η · T(x) - A(η))`, and `κ` is the measure `dη` on
the natural parameter space; the theorem holds for each measure `κ`. The data have `m(x) > 0`,
as in the definition of a conjugate family. The first part is the posterior, and the second part
says that the family is conjugate for a sample of the size `n`. -/
@[book "thm:conj-expfam-conjugate"]
theorem conj_expfam_conjugate {𝒳 : Type*} {k : ℕ} (κ : Measure (Fin k → ℝ))
    (A : (Fin k → ℝ) → ℝ) (h : 𝒳 → ℝ) (T : 𝒳 → Fin k → ℝ) (n : ℕ) :
    (∀ (ν : Fin k → ℝ) (n₀ : ℝ) (x : Fin n → 𝒳),
      0 < conjMarginal κ (conjExpPrior κ A ν n₀)
        (fun η (x : Fin n → 𝒳) => ∏ i, h (x i) * Real.exp (∑ j, η j * T (x i) j - A η)) x →
      Integrable (conjExpKernel A (ν + ∑ i, T (x i)) (n₀ + n)) κ ∧
      conjPosterior κ (conjExpPrior κ A ν n₀)
        (fun η (x : Fin n → 𝒳) => ∏ i, h (x i) * Real.exp (∑ j, η j * T (x i) j - A η)) x =
        conjExpPrior κ A (ν + ∑ i, T (x i)) (n₀ + n)) ∧
      ConjConjugate κ
        {π | ∃ ν n₀, 0 < n₀ ∧ Integrable (conjExpKernel A ν n₀) κ ∧ π = conjExpPrior κ A ν n₀}
        (fun η (x : Fin n → 𝒳) => ∏ i, h (x i) * Real.exp (∑ j, η j * T (x i) j - A η)) := by
  have main : ∀ (ν : Fin k → ℝ) (n₀ : ℝ) (x : Fin n → 𝒳),
      0 < conjMarginal κ (conjExpPrior κ A ν n₀)
        (fun η (x : Fin n → 𝒳) => ∏ i, h (x i) * Real.exp (∑ j, η j * T (x i) j - A η)) x →
      Integrable (conjExpKernel A (ν + ∑ i, T (x i)) (n₀ + n)) κ ∧
      conjPosterior κ (conjExpPrior κ A ν n₀)
        (fun η (x : Fin n → 𝒳) => ∏ i, h (x i) * Real.exp (∑ j, η j * T (x i) j - A η)) x =
        conjExpPrior κ A (ν + ∑ i, T (x i)) (n₀ + n) := by
    intro ν n₀ x hm
    set c := ∫ η, conjExpKernel A ν n₀ η ∂κ with hc
    set C := (∏ i, h (x i)) / c with hC
    have hker : ∀ η, conjExpPrior κ A ν n₀ η *
        (∏ i, h (x i) * Real.exp (∑ j, η j * T (x i) j - A η)) =
        C * conjExpKernel A (ν + ∑ i, T (x i)) (n₀ + n) η := by
      intro η
      have e : ∑ i, (∑ j, η j * T (x i) j - A η) + (∑ j, η j * ν j - n₀ * A η) =
          ∑ j, η j * (ν + ∑ i, T (x i)) j - (n₀ + n) * A η := by
        rw [Finset.sum_sub_distrib, Finset.sum_comm]
        simp only [Pi.add_apply, Finset.sum_apply, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [conjExpPrior, Finset.prod_mul_distrib, ← Real.exp_sum, ← hc, conjExpKernel,
        conjExpKernel, ← e, Real.exp_add, hC]
      ring
    have hmarg : conjMarginal κ (conjExpPrior κ A ν n₀)
        (fun η (x : Fin n → 𝒳) => ∏ i, h (x i) * Real.exp (∑ j, η j * T (x i) j - A η)) x =
        C * ∫ η, conjExpKernel A (ν + ∑ i, T (x i)) (n₀ + n) η ∂κ := by
      simp only [conjMarginal, hker, integral_const_mul]
    have hne := hm.ne'
    rw [hmarg] at hne
    have hC0 : C ≠ 0 := left_ne_zero_of_mul hne
    refine ⟨?_, ?_⟩
    · by_contra hni
      exact right_ne_zero_of_mul hne (integral_undef hni)
    · funext η
      rw [conjPosterior, hmarg, hker, mul_div_mul_left _ _ hC0, conjExpPrior]
  refine ⟨main, ?_⟩
  rintro _ ⟨ν, n₀, hn₀, -, rfl⟩ x hm
  obtain ⟨h1, h2⟩ := main ν n₀ x hm
  exact ⟨_, _, add_pos_of_pos_of_nonneg hn₀ n.cast_nonneg, h1, h2⟩

end ConjugatePosteriors

/-! ### The posterior median -/

section Median

/-- The number `m` is a median of the law `μ` when `μ(θ ≤ m) ≥ 1/2` and `μ(θ ≥ m) ≥ 1/2`. -/
def IsConjMedian (μ : Measure ℝ) (m : ℝ) : Prop :=
  1 / 2 ≤ μ.real (Set.Iic m) ∧ 1 / 2 ≤ μ.real (Set.Ici m)

theorem conj_abs_integrable {post : Measure ℝ} [IsProbabilityMeasure post]
    (h : Integrable id post) (a : ℝ) : Integrable (fun θ : ℝ => conjAbsLoss θ a) post :=
  (h.sub (integrable_const a)).abs

theorem conj_median_le {post : Measure ℝ} [IsProbabilityMeasure post] (h : Integrable id post)
    {m : ℝ} (hm : IsConjMedian post m) (a : ℝ) :
    conjPostLoss post conjAbsLoss m ≤ conjPostLoss post conjAbsLoss a := by
  have aux : ∀ (s : Set ℝ) (d : ℝ), MeasurableSet s → 0 ≤ d → 1 / 2 ≤ post.real s →
      (∀ θ, d * (2 * s.indicator (fun _ => (1 : ℝ)) θ - 1) ≤
        conjAbsLoss θ a - conjAbsLoss θ m) →
      conjPostLoss post conjAbsLoss m ≤ conjPostLoss post conjAbsLoss a := by
    intro s d hs hd h2 hp
    have hi : Integrable (s.indicator fun _ => (1 : ℝ)) post :=
      (integrable_const (1 : ℝ)).indicator hs
    have hle := integral_mono (((hi.const_mul 2).sub (integrable_const (1 : ℝ))).const_mul d)
      ((conj_abs_integrable h a).sub (conj_abs_integrable h m)) hp
    simp only [Pi.sub_apply] at hle
    rw [integral_const_mul, integral_sub (hi.const_mul 2) (integrable_const _),
      integral_const_mul, integral_indicator_const _ hs,
      integral_sub (conj_abs_integrable h a) (conj_abs_integrable h m)] at hle
    simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at hle
    have : 0 ≤ d * (2 * post.real s - 1) := mul_nonneg hd (by linarith)
    unfold conjPostLoss
    linarith
  rcases le_total m a with hma | ham
  · refine aux (Set.Iic m) (a - m) measurableSet_Iic (sub_nonneg.2 hma) hm.1 fun θ => ?_
    by_cases hθ : θ ≤ m
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 hθ), conjAbsLoss, conjAbsLoss,
        abs_of_nonpos (sub_nonpos.2 (hθ.trans hma)), abs_of_nonpos (sub_nonpos.2 hθ)]
      linarith
    · rw [Set.indicator_of_notMem (fun h => hθ (Set.mem_Iic.1 h)), conjAbsLoss, conjAbsLoss,
        abs_of_nonneg (sub_nonneg.2 (not_le.1 hθ).le)]
      linarith [le_abs_self (θ - a)]
  · refine aux (Set.Ici m) (m - a) measurableSet_Ici (sub_nonneg.2 ham) hm.2 fun θ => ?_
    by_cases hθ : m ≤ θ
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 hθ), conjAbsLoss, conjAbsLoss,
        abs_of_nonneg (sub_nonneg.2 (ham.trans hθ)), abs_of_nonneg (sub_nonneg.2 hθ)]
      linarith
    · rw [Set.indicator_of_notMem (fun h => hθ (Set.mem_Ici.1 h)), conjAbsLoss, conjAbsLoss,
        abs_of_nonpos (sub_nonpos.2 (not_le.1 hθ).le)]
      linarith [neg_abs_le (θ - a)]

theorem conj_abs_comp_integrable {𝒳 : Type*} [MeasurableSpace 𝒳] (M : Measure 𝒳)
    [IsProbabilityMeasure M] (post : Kernel 𝒳 ℝ) [IsMarkovKernel post]
    (h1 : Integrable (fun p : 𝒳 × ℝ => p.2) (M ⊗ₘ post)) {δ : 𝒳 → ℝ}
    (hδ : Measurable δ) (hm : ∀ x, IsConjMedian (post x) (δ x)) :
    Integrable (fun p : 𝒳 × ℝ => conjAbsLoss p.2 (δ p.1)) (M ⊗ₘ post) := by
  have hae : ∀ᵐ x ∂M, Integrable id (post x) :=
    ((Measure.integrable_compProd_iff h1.aestronglyMeasurable).1 h1).1
  have hn : Integrable (fun x => ∫ θ, ‖θ‖ ∂post x) M :=
    ((Measure.integrable_compProd_iff h1.aestronglyMeasurable).1 h1).2
  have hmeas : Measurable (fun p : 𝒳 × ℝ => conjAbsLoss p.2 (δ p.1)) := by
    unfold conjAbsLoss
    fun_prop
  have hs1 : ∀ᵐ x ∂M, Integrable (fun θ => conjAbsLoss θ (δ x)) (post x) := by
    filter_upwards [hae] with x hx
    exact conj_abs_integrable hx (δ x)
  have hs2 : StronglyMeasurable fun x => ∫ θ, ‖conjAbsLoss θ (δ x)‖ ∂post x :=
    StronglyMeasurable.integral_kernel_prod_right' (κ := post)
      (f := fun p : 𝒳 × ℝ => ‖conjAbsLoss p.2 (δ p.1)‖) hmeas.norm.stronglyMeasurable
  have hs3 : ∀ᵐ x ∂M, ‖∫ θ, ‖conjAbsLoss θ (δ x)‖ ∂post x‖ ≤ ∫ θ, ‖θ‖ ∂post x := by
    filter_upwards [hae] with x hx
    have h0 := conj_median_le hx (hm x) 0
    have e1 : ∀ θ, ‖conjAbsLoss θ (δ x)‖ = conjAbsLoss θ (δ x) := fun θ =>
      Real.norm_of_nonneg (abs_nonneg _)
    have e2 : ∀ θ : ℝ, ‖θ‖ = conjAbsLoss θ 0 := fun θ => by
      rw [conjAbsLoss, sub_zero, Real.norm_eq_abs]
    rw [Real.norm_of_nonneg (integral_nonneg fun θ => norm_nonneg _)]
    simp only [e1, e2]
    exact h0
  exact (Measure.integrable_compProd_iff hmeas.aestronglyMeasurable).2
    ⟨hs1, hn.mono' hs2.aestronglyMeasurable hs3⟩

/-- If `E|θ| < ∞`, then `ρ(a | x) = E(|θ - a| | x)` is smallest when `a` is a median of the
posterior. So a posterior median is a Bayes estimator for the absolute loss.

In Lean: the law `J` of `(θ, X)` is given by the marginal law `M` of `X` and the kernel `post` of
the posterior laws. The estimator `δ` is measurable, and `δ x` is a median of `post x` for
each `x`. -/
@[book "prop:conj-posterior-median"]
theorem conj_posterior_median {𝒳 : Type*} [MeasurableSpace 𝒳] (M : Measure 𝒳)
    [IsProbabilityMeasure M] (post : Kernel 𝒳 ℝ) [IsMarkovKernel post]
    (hint : Integrable (fun p : ℝ × 𝒳 => p.1) ((M ⊗ₘ post).map Prod.swap)) {δ : 𝒳 → ℝ}
    (hδ : Measurable δ) (hm : ∀ x, IsConjMedian (post x) (δ x)) :
    (∀ x, Integrable id (post x) →
      ∀ a, conjPostLoss (post x) conjAbsLoss (δ x) ≤ conjPostLoss (post x) conjAbsLoss a) ∧
      IsConjBayes ((M ⊗ₘ post).map Prod.swap) conjAbsLoss δ := by
  have hmap : ∀ g : ℝ × 𝒳 → ℝ, (Integrable g ((M ⊗ₘ post).map Prod.swap) ↔
      Integrable (fun p : 𝒳 × ℝ => g (p.2, p.1)) (M ⊗ₘ post)) := fun g =>
    integrable_map_equiv (MeasurableEquiv.prodComm (α := 𝒳) (β := ℝ)) g
  have hmapI : ∀ g : ℝ × 𝒳 → ℝ, ∫ p, g p ∂((M ⊗ₘ post).map Prod.swap) =
      ∫ p, g (p.2, p.1) ∂(M ⊗ₘ post) := fun g =>
    integral_map_equiv (MeasurableEquiv.prodComm (α := 𝒳) (β := ℝ)) g
  have h1 : Integrable (fun p : 𝒳 × ℝ => p.2) (M ⊗ₘ post) := (hmap _).1 hint
  have hae : ∀ᵐ x ∂M, Integrable id (post x) :=
    ((Measure.integrable_compProd_iff h1.aestronglyMeasurable).1 h1).1
  have hδi : Integrable (fun p : 𝒳 × ℝ => conjAbsLoss p.2 (δ p.1)) (M ⊗ₘ post) :=
    conj_abs_comp_integrable M post h1 hδ hm
  refine ⟨fun x hx a => conj_median_le hx (hm x) a, (hmap _).2 hδi, fun δ' hδ' => ?_⟩
  have h3 := (hmap _).1 hδ'
  have e : ∀ θ a : ℝ, ‖conjAbsLoss θ a‖ = conjAbsLoss θ a := fun θ a =>
    Real.norm_of_nonneg (abs_nonneg _)
  rw [conjBayesRisk, conjBayesRisk, hmapI, hmapI, Measure.integral_compProd hδi,
    Measure.integral_compProd h3]
  refine integral_mono_ae ?_ ?_ (hae.mono fun x hx => conj_median_le hx (hm x) (δ' x))
  · simpa only [e] using ((Measure.integrable_compProd_iff hδi.1).1 hδi).2
  · simpa only [e] using ((Measure.integrable_compProd_iff h3.1).1 h3).2

end Median

/-! ### The Jeffreys prior in a new parameter -/

/-- Let `φ = g(θ)` with `g` smooth and strictly monotone, with `g' ≠ 0`. The Jeffreys prior
computed in the parameter `φ` is the law of `g(θ)` when `θ` has the Jeffreys prior computed in
`θ`.

In Lean: `g` is a homeomorphism of an open set of `ℝ` onto an open set, with a derivative
`g' ≠ 0`; a smooth and strictly monotone function on an open interval with `g' ≠ 0` is such a
map. The two priors are the measures with the densities `√I`, and `ln f(x; θ)` has a derivative
in `θ`. -/
@[book "prop:conj-jeffreys-invariant"]
theorem conj_jeffreys_invariant {𝒳 : Type*} [MeasurableSpace 𝒳] (P : ℝ → Measure 𝒳)
    (f : ℝ → 𝒳 → ℝ) (g : OpenPartialHomeomorph ℝ ℝ) (g' : ℝ → ℝ)
    (hg : ∀ θ ∈ g.source, HasDerivAt g (g' θ) θ) (h0 : ∀ θ ∈ g.source, g' θ ≠ 0)
    (hf : ∀ θ ∈ g.source, ∀ x, DifferentiableAt ℝ (fun θ => Real.log (f θ x)) θ) :
    ((volume.restrict g.source).withDensity fun θ =>
        ENNReal.ofReal (conjJeffreys P f θ)).map g =
      (volume.restrict g.target).withDensity fun φ =>
        ENNReal.ofReal (conjJeffreys (fun φ => P (g.symm φ)) (fun φ => f (g.symm φ)) φ) := by
  have key : ∀ θ ∈ g.source, conjJeffreys (fun φ => P (g.symm φ)) (fun φ => f (g.symm φ)) (g θ) =
      |g' θ|⁻¹ * conjJeffreys P f θ := by
    intro θ hθ
    have hinv : g.symm (g θ) = θ := g.left_inv hθ
    have hs : HasDerivAt g.symm (g' θ)⁻¹ (g θ) := by
      refine g.hasDerivAt_symm (g.map_source hθ) (h0 θ hθ) ?_
      rw [hinv]
      exact hg θ hθ
    have hscore : ∀ x, mleScore (fun φ => f (g.symm φ)) (g θ) x =
        (g' θ)⁻¹ * mleScore f θ x := by
      intro x
      have h1 : HasDerivAt (fun θ => Real.log (f θ x)) (mleScore f θ x) (g.symm (g θ)) := by
        rw [hinv]
        exact (hf θ hθ x).hasDerivAt
      have h2 := (h1.comp (g θ) hs).deriv
      rw [mul_comm, ← h2]
      rfl
    have hF : mleFisher (fun φ => P (g.symm φ)) (fun φ => f (g.symm φ)) (g θ) =
        (g' θ)⁻¹ ^ 2 * mleFisher P f θ := by
      simp only [mleFisher, hscore, hinv, mul_pow, integral_const_mul]
    rw [conjJeffreys, conjJeffreys, hF, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_inv]
  ext B hB
  have hgm : AEMeasurable g ((volume.restrict g.source).withDensity fun θ =>
      ENNReal.ofReal (conjJeffreys P f θ)) :=
    (g.continuousOn.aemeasurable g.open_source.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hset : MeasurableSet (g ⁻¹' B ∩ g.source) := by
    have h1 := (continuousOn_iff_continuous_domRestrict.1 g.continuousOn).measurable hB
    have h2 := g.open_source.measurableSet.subtype_image h1
    convert h2 using 1
    ext θ
    constructor
    · rintro ⟨h3, h4⟩
      exact ⟨⟨θ, h4⟩, h3, rfl⟩
    · rintro ⟨⟨θ', h4⟩, h3, rfl⟩
      exact ⟨h3, h4⟩
  have himg : B ∩ g.target = g '' (g ⁻¹' B ∩ g.source) := by
    ext φ
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨g.symm φ, ⟨?_, g.map_target h2⟩, g.right_inv h2⟩
      rw [Set.mem_preimage, g.right_inv h2]
      exact h1
    · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, g.map_source h2⟩
  rw [Measure.map_apply_of_aemeasurable hgm hB, withDensity_apply', withDensity_apply _ hB,
    Measure.restrict_restrict' g.open_source.measurableSet,
    Measure.restrict_restrict' g.open_target.measurableSet, himg,
    lintegral_image_eq_lintegral_abs_deriv_mul hset
      (fun θ hθ => (hg θ hθ.2).hasDerivWithinAt) (g.injOn.mono Set.inter_subset_right)]
  refine setLIntegral_congr_fun hset fun θ hθ => ?_
  have hpos : 0 < |g' θ| := abs_pos.2 (h0 θ hθ.2)
  rw [key θ hθ.2, ← ENNReal.ofReal_mul (abs_nonneg _), mul_inv_cancel_left₀ hpos.ne']

/-! ### Concentration of the posterior -/

section Concentration

open Filter Topology

/-- The mean of a function of `p` near `p₀` for a beta law, from the first two moments. -/
theorem conj_beta_tail_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ p in {p | ε < |p - p₀|}, betaPDFReal a b p ≤
      (a / (a + b) * ((a + 1) / (a + b + 1)) - 2 * p₀ * (a / (a + b)) + p₀ ^ 2) / ε ^ 2 := by
  obtain ⟨i1, m1⟩ := conj_beta_mean ha hb
  obtain ⟨i2, m2⟩ := conj_beta_second ha hb
  have i0 := conj_beta_integrable ha hb
  have m0 := conj_beta_integral ha hb
  have hs : MeasurableSet {p : ℝ | ε < |p - p₀|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have i3 : Integrable (fun p => p ^ 2 * betaPDFReal a b p -
      2 * p₀ * (p * betaPDFReal a b p)) := i2.sub (i1.const_mul _)
  have i4 : Integrable (fun p => p ^ 2 * betaPDFReal a b p -
      2 * p₀ * (p * betaPDFReal a b p) + p₀ ^ 2 * betaPDFReal a b p) := i3.add (i0.const_mul _)
  have e : a / (a + b) * ((a + 1) / (a + b + 1)) - 2 * p₀ * (a / (a + b)) + p₀ ^ 2 =
      ∫ p, (p ^ 2 * betaPDFReal a b p - 2 * p₀ * (p * betaPDFReal a b p) +
        p₀ ^ 2 * betaPDFReal a b p) := by
    rw [integral_add i3 (i0.const_mul _), integral_sub i2 (i1.const_mul _), integral_const_mul,
      integral_const_mul, m0, m1, m2, mul_one]
  rw [← integral_indicator hs, e, ← integral_div]
  refine integral_mono (i0.indicator hs) (i4.div_const _) fun p => ?_
  have hβ := conj_beta_nonneg ha hb p
  have hR : (p ^ 2 * betaPDFReal a b p - 2 * p₀ * (p * betaPDFReal a b p) +
      p₀ ^ 2 * betaPDFReal a b p) / ε ^ 2 = (p - p₀) ^ 2 / ε ^ 2 * betaPDFReal a b p := by ring
  dsimp only
  rw [hR]
  by_cases hp : p ∈ {p : ℝ | ε < |p - p₀|}
  · rw [Set.indicator_of_mem hp]
    have h1 : 1 ≤ (p - p₀) ^ 2 / ε ^ 2 := by
      rw [one_le_div (by positivity), ← sq_abs (p - p₀)]
      exact pow_le_pow_left₀ hε.le (le_of_lt hp) 2
    nlinarith
  · rw [Set.indicator_of_notMem hp]
    positivity

/-- Let `X_1, X_2, ...` be independent Bernoulli(`p_0`) trials, let `K_n = X_1 + ... + X_n`, and
let the prior be `Beta(a, b)`. For every `ε > 0`, with the probability 1,
`P(|p - p_0| > ε | K_n) → 0` as `n → ∞`.

In Lean: trial `i` is a success when `X i = 1`, `p_0 = P(X 0 = 1)`, and `K_n` is the number of
successes in the first `n` trials. -/
@[book "prop:conj-concentration"]
theorem conj_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ∫ p in {p | ε < |p - P.real (X 0 ⁻¹' {1})|},
      conjPosterior volume (betaPDFReal a b) (conjBinomMass n)
        (Finset.univ.filter fun i : Fin n => X i ω = 1).card p) atTop (𝓝 0) := by
  set p₀ := P.real (X 0 ⁻¹' {1}) with hp₀
  filter_upwards [desc_count_freq X hX hind hid (measurableSet_singleton (1 : ℝ))] with ω hω
  set K : ℕ → ℕ := fun n => (Finset.univ.filter fun i : Fin n => X i ω = 1).card with hK
  have hlim : Tendsto (fun n : ℕ => (K n : ℝ) / n) atTop (𝓝 p₀) := by
    simpa only [Set.mem_singleton_iff] using hω
  have hKn : ∀ n, K n ≤ n := fun n => (Finset.card_filter_le _ _).trans (by simp)
  have hratio : ∀ c d : ℝ, Tendsto (fun n : ℕ => (c + K n) / (d + n)) atTop (𝓝 p₀) := by
    intro c d
    have h1 := ((tendsto_const_div_atTop_nhds_zero_nat c).add hlim).div
      ((tendsto_const_div_atTop_nhds_zero_nat d).add_const 1) (by norm_num)
    rw [zero_add, zero_add, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Pi.div_apply]
    rw [← add_div, div_add_one hn0, div_div_div_cancel_right₀ hn0]
  have hup : Tendsto (fun n : ℕ => ((a + K n) / (a + b + n) * ((a + 1 + K n) / (a + b + 1 + n)) -
      2 * p₀ * ((a + K n) / (a + b + n)) + p₀ ^ 2) / ε ^ 2) atTop (𝓝 0) := by
    have h1 := ((((hratio a (a + b)).mul (hratio (a + 1) (a + b + 1))).sub
      ((hratio a (a + b)).const_mul (2 * p₀))).add_const (p₀ ^ 2)).div_const (ε ^ 2)
    have e : (p₀ * p₀ - 2 * p₀ * p₀ + p₀ ^ 2) / ε ^ 2 = 0 := by
      rw [show p₀ * p₀ - 2 * p₀ * p₀ + p₀ ^ 2 = 0 by ring, zero_div]
    rwa [e] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => ?_)
    fun n => ?_
  · have hn : (K n : ℝ) ≤ n := by exact_mod_cast hKn n
    have h1 : 0 < a + K n := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _)
    dsimp only
    rw [conj_beta_binomial ha hb (hKn n)]
    exact integral_nonneg fun p => conj_beta_nonneg h1 (by linarith) p
  · have hn : (K n : ℝ) ≤ n := by exact_mod_cast hKn n
    have h1 : 0 < a + K n := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _)
    have h2 : 0 < b + n - K n := by linarith
    dsimp only
    rw [conj_beta_binomial ha hb (hKn n)]
    refine (conj_beta_tail_le h1 h2 p₀ hε).trans (le_of_eq ?_)
    rw [show a + K n + (b + n - K n) = a + b + n by ring,
      show a + K n + 1 = a + 1 + K n by ring, show a + b + n + 1 = a + b + 1 + n by ring]

end Concentration

end

end

end Math3.P2
