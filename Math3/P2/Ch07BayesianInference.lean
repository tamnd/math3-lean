/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Math3.P2.Ch04MaximumLikelihood

/-!
# P2 Chapter 7: Bayesian inference

This module states and proves results of Chapter 7 of the volume P2.

* Priors, the joint law, the marginal law and the posterior density.
* The posterior mean of the beta-binomial model as a weighted mean.
* Sequential updating of the posterior.
* Conjugate families, credible sets and highest posterior density sets.
* Loss, risk, posterior expected loss, Bayes risk and Bayes estimators.
* The posterior mean minimizes the posterior expected squared loss.
* The posterior predictive density, improper priors, the Jeffreys prior and the Bayes factor.

Not stated here: the beta-binomial, gamma-Poisson, normal-normal and normal-gamma posteriors,
the conjugate priors of exponential families, the rule of succession, the beta-binomial
predictive law, the flat-prior `t` result, the posterior median as the Bayes estimator for the
absolute loss, part 2 of the optimality of the posterior mean, the invariance of the Jeffreys
prior, and the concentration of the posterior.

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

In Lean: the identity of the two forms of the posterior mean, for `a, b, n > 0`. -/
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

In Lean: part 1, for the posterior law `post`. -/
@[book "thm:conj-posterior-mean-optimal"]
theorem conj_posterior_mean_optimal (post : Measure ℝ) [IsProbabilityMeasure post]
    (h : MemLp id 2 post) (a : ℝ) :
    conjPostLoss post conjSqLoss (∫ θ, θ ∂post) ≤ conjPostLoss post conjSqLoss a ∧
      conjPostLoss post conjSqLoss (∫ θ, θ ∂post) = variance id post := by
  rw [conj_post_sq_loss post h, conj_post_sq_loss post h, sub_self]
  exact ⟨by nlinarith [sq_nonneg ((∫ θ, θ ∂post) - a)], by ring⟩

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

end

end Math3.P2
