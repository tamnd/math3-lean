/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Gaussian.Real
import Math3.P2.Ch03PointEstimation

/-!
# P2 Chapter 4: maximum likelihood

This module states and proves results of Chapter 4 of the volume P2.

* The likelihood, the log-likelihood and maximum likelihood estimators, with the invariance of
  the maximum likelihood estimate under a map of the parameter.
* The score, the Fisher information and efficient estimators.
* The Kullback-Leibler divergence of two densities and Gibbs' inequality, from Mathlib.
* Asymptotically normal estimators, the observed information and the profile likelihood.

Not stated here: the maximum likelihood estimator in an exponential family, the mean of the
score, the information identity, the additivity of the information, the bound of Cramér and
Rao and its case of equality, the consistency of the maximum likelihood estimator for a finite
and for an open parameter space, the asymptotic normality of the maximum likelihood estimator,
and Fisher scoring in an exponential family.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P2

open MeasureTheory ProbabilityTheory Finset Filter InformationTheory
open scoped Topology ENNReal NNReal

/-! ### The likelihood -/

section Likelihood

variable {Θ 𝒳 : Type*} {n : ℕ}

/-- Let `{f(·; θ) : θ ∈ Θ}` be a model given by mass functions or by densities, and let `x` be
the observed data. The **likelihood** of `θ` is the function `L(θ) = L(θ; x) = f(x; θ)`,
`θ ∈ Θ`. For a sample `x = (x_1, ..., x_n)` of independent observations with the common mass or
density function `f(·; θ)`, the likelihood is the product `L_n(θ) = ∏ f(x_i; θ)`. Where
`L_n(θ) > 0`, the **log-likelihood** is `ℓ_n(θ) = ln L_n(θ) = ∑ ln f(x_i; θ)`, and we put
`ℓ_n(θ) = -∞` where `L_n(θ) = 0`.

In Lean: `mleLik f x θ` is `L_n(θ)` for the sample `x`, with `f θ` the mass or density
function. -/
@[book "def:mle-likelihood"]
def mleLik (f : Θ → 𝒳 → ℝ) (x : Fin n → 𝒳) (θ : Θ) : ℝ := ∏ i, f θ (x i)

/-- The log-likelihood `ℓ_n(θ) = ∑ ln f(x_i; θ)` where `L_n(θ) > 0`, and `-∞` where
`L_n(θ) = 0`. -/
@[book "def:mle-likelihood"]
noncomputable def mleLogLik (f : Θ → 𝒳 → ℝ) (x : Fin n → 𝒳) (θ : Θ) : EReal :=
  if mleLik f x θ = 0 then ⊥ else ((∑ i, Real.log (f θ (x i)) : ℝ) : EReal)

/-- Let `L_n` be the likelihood of a model with the parameter space `Θ`. A **maximum likelihood
estimate** is a value `θ̂ ∈ Θ` with `L_n(θ̂) = sup_{θ ∈ Θ} L_n(θ)`. When such a value exists for
every possible sample and is chosen by a fixed rule `θ̂ = t(x)`, the estimator `θ̂_n = t(X)` is
a **maximum likelihood estimator** of `θ`, or MLE.

In Lean: `IsMleEstimate L θ̂` says that `L` takes its largest value at `θ̂`. -/
@[book "def:mle-mle"]
def IsMleEstimate {Γ : Type*} (L : Γ → ℝ) (θh : Γ) : Prop := ∀ θ, L θ ≤ L θh

/-- The rule `t` is a maximum likelihood estimator when `t x` is a maximum likelihood estimate
for every sample `x`. -/
@[book "def:mle-mle"]
def IsMle (f : Θ → 𝒳 → ℝ) (t : (Fin n → 𝒳) → Θ) : Prop :=
  ∀ x, IsMleEstimate (mleLik f x) (t x)

/-- The likelihood induced by a map `g` of the parameter:
`L*(γ) = sup {L(θ) : g(θ) = γ}`. -/
noncomputable def mleInduced {Γ : Type*} (L : Θ → ℝ) (g : Θ → Γ) (γ : Γ) : ℝ :=
  ⨆ θ : {θ // g θ = γ}, L θ

/-- If `θ̂` is an MLE of `θ`, then `g(θ̂)` is an MLE of `g(θ)`, for any function `g` on `Θ`.

In Lean: the likelihood of `g(θ)` is the induced likelihood `mleInduced L g`, and the
likelihood `L` is nonnegative. -/
@[book "prop:mle-invariance"]
theorem mle_invariance {Γ : Type*} {L : Θ → ℝ} (hL : ∀ θ, 0 ≤ L θ) {θh : Θ}
    (h : IsMleEstimate L θh) (g : Θ → Γ) : IsMleEstimate (mleInduced L g) (g θh) := by
  have hbdd : BddAbove (Set.range fun θ : {θ // g θ = g θh} => L θ) := by
    refine ⟨L θh, ?_⟩
    rintro _ ⟨θ, rfl⟩
    exact h θ
  have htop : L θh ≤ mleInduced L g (g θh) := le_ciSup hbdd ⟨θh, rfl⟩
  intro γ
  exact (Real.iSup_le (fun θ => h θ) (hL θh)).trans htop

end Likelihood

/-! ### The score and the information -/

section Information

variable {𝒳 : Type*} {n : ℕ}

/-- The **score** of a sample is the derivative of the log-likelihood,
`S_n(θ) = ℓ_n'(θ) = ∑ ∂/∂θ ln f(x_i; θ)`. We write `S(θ; x) = ∂/∂θ ln f(x; θ)` for the score of
one observation.

In Lean: `mleScore f θ x` is `S(θ; x)`, for a real parameter. -/
@[book "def:mle-score"]
noncomputable def mleScore (f : ℝ → 𝒳 → ℝ) (θ : ℝ) (x : 𝒳) : ℝ :=
  deriv (fun θ => Real.log (f θ x)) θ

/-- The score `S_n(θ) = ∑ S(θ; x_i)` of a sample. -/
@[book "def:mle-score"]
noncomputable def mleScoreSample (f : ℝ → 𝒳 → ℝ) (x : Fin n → 𝒳) (θ : ℝ) : ℝ :=
  ∑ i, mleScore f θ (x i)

variable [MeasurableSpace 𝒳]

/-- The **Fisher information** of one observation is `I(θ) = E_θ[S(θ; X)²] = Var_θ S(θ; X)`.
The information of a sample `X_1, ..., X_n` is `I_n(θ) = Var_θ S_n(θ)`.

In Lean: `mleFisher P f θ` is `E_θ[S(θ; X)²]`. The equality with the variance uses the mean
of the score and is not stated. -/
@[book "def:mle-fisher-information"]
noncomputable def mleFisher (P : ℝ → Measure 𝒳) (f : ℝ → 𝒳 → ℝ) (θ : ℝ) : ℝ :=
  ∫ x, mleScore f θ x ^ 2 ∂P θ

/-- The information `I_n(θ) = Var_θ S_n(θ)` of a sample, with `P θ` the joint law. -/
@[book "def:mle-fisher-information"]
noncomputable def mleFisherSample (P : ℝ → Measure (Fin n → 𝒳)) (f : ℝ → 𝒳 → ℝ) (θ : ℝ) :
    ℝ :=
  variance (fun x => mleScoreSample f x θ) (P θ)

/-- An unbiased estimator `T` of `g(θ)` is an **efficient estimator** when its variance equals
the Cramér-Rao bound `g'(θ)² / (n I(θ))` for every `θ ∈ Θ`.

In Lean: `P θ` is the joint law of the sample and `P₁ θ` the law of one observation. -/
@[book "def:mle-efficient"]
def MleEfficient (P : ℝ → Measure (Fin n → 𝒳)) (P₁ : ℝ → Measure 𝒳) (f : ℝ → 𝒳 → ℝ)
    (t : (Fin n → 𝒳) → ℝ) (g : ℝ → ℝ) : Prop :=
  PestUnbiased P t g ∧ ∀ θ, variance t (P θ) = deriv g θ ^ 2 / (n * mleFisher P₁ f θ)

/-- The **observed information** of a sample is `J_n(θ) = -ℓ_n''(θ)`, the curvature of the
log-likelihood. At the MLE we write `J_n(θ̂)`. For a vector parameter, `J_n(θ) = -∇² ℓ_n(θ)` is
minus the Hessian matrix.

In Lean: a real parameter, with `ℓ_n(θ) = ∑ ln f(x_i; θ)`. The vector case is not
defined. -/
@[book "def:mle-observed-information"]
noncomputable def mleObsInfo (f : ℝ → 𝒳 → ℝ) (x : Fin n → 𝒳) (θ : ℝ) : ℝ :=
  -deriv (deriv fun θ => ∑ i, Real.log (f θ (x i))) θ

end Information

/-! ### The Kullback-Leibler divergence -/

section Divergence

variable {α : Type*} [MeasurableSpace α]

/-- Let `f` and `g` be two densities, or two mass functions, on the same space. The
**Kullback-Leibler divergence** of `g` from `f` is
`D(f ‖ g) = E_f[ln(f(X)/g(X))] = ∫ f(x) ln(f(x)/g(x)) dx`, where `X` has the law `f`, the
integral runs over the set where `f > 0`, and `D(f ‖ g) = ∞` when `g = 0` on a set of positive
`f`-probability.

In Lean: the divergence `klDiv` of Mathlib of the laws with the densities `f` and `g` for a
measure `ν`. For probability densities it is the integral above. -/
@[book "def:mle-kl"]
noncomputable def mleKl (ν : Measure α) (f g : α → ℝ≥0∞) : ℝ≥0∞ :=
  klDiv (ν.withDensity f) (ν.withDensity g)

/-- For any two densities or mass functions `f` and `g`, `D(f ‖ g) ≥ 0`, with equality if and
only if `g = f` almost everywhere on the set where `f > 0`.

In Lean: for densities with finite integrals for a σ-finite measure `ν`, the equality case is
`f = g` almost everywhere. For probability densities this is the same as `g = f` almost
everywhere on the set where `f > 0`. -/
@[book "thm:mle-gibbs"]
theorem mle_gibbs {ν : Measure α} [SigmaFinite ν] {f g : α → ℝ≥0∞} (hf : AEMeasurable f ν)
    (hg : AEMeasurable g ν) (hf1 : ∫⁻ x, f x ∂ν ≠ ∞) (hg1 : ∫⁻ x, g x ∂ν ≠ ∞) :
    0 ≤ mleKl ν f g ∧ (mleKl ν f g = 0 ↔ f =ᵐ[ν] g) := by
  have := isFiniteMeasure_withDensity hf1
  have := isFiniteMeasure_withDensity hg1
  refine ⟨zero_le _, ?_⟩
  rw [mleKl, klDiv_eq_zero_iff, withDensity_eq_iff_of_sigmaFinite hf hg]

end Divergence

/-! ### Asymptotic normality and the profile likelihood -/

/-- A sequence of estimators `θ̂_n` is an **asymptotically normal estimator** of `θ` with the
asymptotic variance `v(θ) > 0` when `√n (θ̂_n - θ) → N(0, v(θ))` in distribution under `P_θ`,
for every `θ ∈ Θ`.

In Lean: a real parameter, and the limit is the identity map under the law `N(0, v(θ))`. -/
@[book "def:mle-asymptotic-normal"]
def MleAsympNormal {Ω : Type*} [MeasurableSpace Ω] (P : ℝ → Measure Ω)
    [∀ θ, IsProbabilityMeasure (P θ)] (θh : ℕ → Ω → ℝ) (v : ℝ → ℝ≥0) : Prop :=
  ∀ θ, 0 < v θ ∧ TendstoInDistribution (fun n x => √n * (θh n x - θ)) atTop id
    (fun _ => P θ) (gaussianReal 0 (v θ))

/-- Let the parameter be `(ψ, λ)`, where `ψ` is of interest and `λ` is a nuisance parameter.
The **profile likelihood** of `ψ` is `ℓ_p(ψ) = sup_λ ℓ_n(ψ, λ)`.

In Lean: the log-likelihood takes values in `EReal`, as `mleLogLik` does. -/
@[book "def:mle-profile"]
noncomputable def mleProfile {Ψ Λ : Type*} (ℓ : Ψ → Λ → EReal) (ψ : Ψ) : EReal :=
  ⨆ l, ℓ ψ l

end Math3.P2
