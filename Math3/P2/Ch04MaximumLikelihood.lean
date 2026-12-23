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
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Moments.Tilted
import Mathlib.Probability.CondVar
import Math3.P2.Ch03PointEstimation

/-!
# P2 Chapter 4: maximum likelihood

This module states and proves results of Chapter 4 of the volume P2.

* The likelihood, the log-likelihood and maximum likelihood estimators, with the invariance of
  the maximum likelihood estimate under a map of the parameter.
* The score, the Fisher information and efficient estimators.
* The Kullback-Leibler divergence of two densities and Gibbs' inequality, from Mathlib.
* Asymptotically normal estimators, the observed information and the profile likelihood.
* The mean of the score, the information identity, and the information of a sample.
* The bound of Cramér and Rao, and its case of equality.
* The moments of an exponential family from the log-normalizer, its maximum likelihood estimator
  and Fisher scoring.
* The consistency of the maximum likelihood estimator for a finite and for an open parameter space.

Not stated here: the asymptotic normality of the maximum likelihood estimator.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P2

noncomputable section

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
def mleLogLik (f : Θ → 𝒳 → ℝ) (x : Fin n → 𝒳) (θ : Θ) : EReal :=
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
def mleInduced {Γ : Type*} (L : Θ → ℝ) (g : Θ → Γ) (γ : Γ) : ℝ :=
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
  exact (Real.iSup_le (f := fun θ : {θ // g θ = γ} => L θ) (fun θ => h θ) (hL θh)).trans htop

end Likelihood

/-! ### The score and the information -/

section Information

variable {𝒳 : Type*} {n : ℕ}

/-- The **score** of a sample is the derivative of the log-likelihood,
`S_n(θ) = ℓ_n'(θ) = ∑ ∂/∂θ ln f(x_i; θ)`. We write `S(θ; x) = ∂/∂θ ln f(x; θ)` for the score of
one observation.

In Lean: `mleScore f θ x` is `S(θ; x)`, for a real parameter. -/
@[book "def:mle-score"]
def mleScore (f : ℝ → 𝒳 → ℝ) (θ : ℝ) (x : 𝒳) : ℝ :=
  deriv (fun θ => Real.log (f θ x)) θ

/-- The score `S_n(θ) = ∑ S(θ; x_i)` of a sample. -/
@[book "def:mle-score"]
def mleScoreSample (f : ℝ → 𝒳 → ℝ) (x : Fin n → 𝒳) (θ : ℝ) : ℝ :=
  ∑ i, mleScore f θ (x i)

variable [MeasurableSpace 𝒳]

/-- The **Fisher information** of one observation is `I(θ) = E_θ[S(θ; X)²] = Var_θ S(θ; X)`.
The information of a sample `X_1, ..., X_n` is `I_n(θ) = Var_θ S_n(θ)`.

In Lean: `mleFisher P f θ` is `E_θ[S(θ; X)²]`.

Partial: That `E_θ[S(θ; X)²]` is the variance of the score is left out. -/
@[book "def:mle-fisher-information"]
def mleFisher (P : ℝ → Measure 𝒳) (f : ℝ → 𝒳 → ℝ) (θ : ℝ) : ℝ :=
  ∫ x, mleScore f θ x ^ 2 ∂P θ

/-- The information `I_n(θ) = Var_θ S_n(θ)` of a sample, with `P θ` the joint law. -/
@[book "def:mle-fisher-information"]
def mleFisherSample (P : ℝ → Measure (Fin n → 𝒳)) (f : ℝ → 𝒳 → ℝ) (θ : ℝ) :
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

In Lean: a real parameter, with `ℓ_n(θ) = ∑ ln f(x_i; θ)`.

Partial: The case of a vector parameter is left out. -/
@[book "def:mle-observed-information"]
def mleObsInfo (f : ℝ → 𝒳 → ℝ) (x : Fin n → 𝒳) (θ : ℝ) : ℝ :=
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
def mleKl (ν : Measure α) (f g : α → ℝ≥0∞) : ℝ≥0∞ :=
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
  refine ⟨zero_le, ?_⟩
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
  ∀ θ, 0 < v θ ∧ TendstoInDistribution (fun (n : ℕ) x => √(n : ℝ) * (θh n x - θ)) atTop id
    (fun _ => P θ) (gaussianReal 0 (v θ))

/-- Let the parameter be `(ψ, λ)`, where `ψ` is of interest and `λ` is a nuisance parameter.
The **profile likelihood** of `ψ` is `ℓ_p(ψ) = sup_λ ℓ_n(ψ, λ)`.

In Lean: the log-likelihood takes values in `EReal`, as `mleLogLik` does. -/
@[book "def:mle-profile"]
def mleProfile {Ψ Λ : Type*} (ℓ : Ψ → Λ → EReal) (ψ : Ψ) : EReal :=
  ⨆ l, ℓ ψ l

/-! ### Laws with a density -/

section Law

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳} {n : ℕ} {f : 𝒳 → ℝ}

/-- The law with the density `f` for the measure `ν`. A mass function is a density for the
counting measure. -/
def mleLaw (ν : Measure 𝒳) (f : 𝒳 → ℝ) : Measure 𝒳 := ν.withDensity fun x => ENNReal.ofReal (f x)

/-- The function `f` is a probability density for the measure `ν`. -/
structure MleDensity (ν : Measure 𝒳) (f : 𝒳 → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  integral_eq_one : ∫ x, f x ∂ν = 1

theorem mle_integral (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (g : 𝒳 → ℝ) :
    ∫ x, g x ∂mleLaw ν f = ∫ x, f x * g x ∂ν := by
  rw [mleLaw, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]

theorem mle_integrable_iff (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (g : 𝒳 → ℝ) :
    Integrable g (mleLaw ν f) ↔ Integrable (fun x => f x * g x) ν := by
  rw [mleLaw, integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]

/-- Under the law with the density `f`, the density is positive with probability 1. -/
theorem mle_law_pos (hm : Measurable f) : ∀ᵐ x ∂mleLaw ν f, 0 < f x := by
  rw [mleLaw, ae_withDensity_iff hm.ennreal_ofReal]
  exact ae_of_all _ fun x hx => by
    rwa [ne_eq, ENNReal.ofReal_eq_zero, not_le] at hx

theorem mle_integrable_of_one {g : 𝒳 → ℝ} (h : ∫ x, g x ∂ν = 1) : Integrable g ν := by
  by_contra hi
  rw [integral_undef hi] at h
  exact zero_ne_one h

theorem MleDensity.integrable (h : MleDensity ν f) : Integrable f ν :=
  mle_integrable_of_one h.integral_eq_one

theorem MleDensity.isProb (h : MleDensity ν f) : IsProbabilityMeasure (mleLaw ν f) :=
  ⟨by rw [mleLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable (ae_of_all _ h.nonneg),
    h.integral_eq_one, ENNReal.ofReal_one]⟩

/-- The joint law of a sample has the joint density. -/
theorem mle_pi_law [SigmaFinite ν] (h : MleDensity ν f) (n : ℕ) :
    (Measure.pi fun _ : Fin n => mleLaw ν f) =
      mleLaw (Measure.pi fun _ : Fin n => ν) fun x => ∏ i, f (x i) := by
  have := h.isProb
  refine Measure.pi_eq fun s hs => ?_
  rw [mleLaw, withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod (f := fun _ => f) fun i => h.integrable.restrict)
      (ae_of_all _ fun x => prod_nonneg fun i _ => h.nonneg _),
    integral_fintype_prod_eq_prod (fun _ => f),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg h.nonneg]
  refine prod_congr rfl fun i _ => ?_
  rw [mleLaw, withDensity_apply _ (hs i),
    ofReal_integral_eq_lintegral_ofReal h.integrable.restrict (ae_of_all _ h.nonneg)]

theorem MleDensity.pi [SigmaFinite ν] (h : MleDensity ν f) (n : ℕ) :
    MleDensity (Measure.pi fun _ : Fin n => ν) fun x => ∏ i, f (x i) where
  meas := Finset.measurable_fun_prod _ fun i _ => h.meas.comp (measurable_pi_apply i)
  nonneg x := prod_nonneg fun i _ => h.nonneg _
  integral_eq_one := by
    rw [integral_fintype_prod_eq_prod (fun _ => f)]
    simp only [h.integral_eq_one, prod_const_one]

omit [MeasurableSpace 𝒳] in
/-- A positive likelihood is the exponential of the log-likelihood. -/
theorem mle_lik_exp {Θ : Type*} {f : Θ → 𝒳 → ℝ} {x : Fin n → 𝒳} {θ : Θ}
    (h : ∀ i, 0 < f θ (x i)) : mleLik f x θ = Real.exp (∑ i, Real.log (f θ (x i))) := by
  rw [Real.exp_sum, mleLik]
  exact prod_congr rfl fun i _ => (Real.exp_log (h i)).symm

end Law

/-! ### The information identity and the bound of Cramér and Rao -/

section CramerRao

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳} {n : ℕ} {f : ℝ → 𝒳 → ℝ} {Θ : Set ℝ}
  {θ : ℝ}

/-- The regularity conditions for a model `f(x; θ)` with a real parameter: `Θ` is an open
interval, the set where `f(x; θ) > 0` does not depend on `θ`, the function `θ ↦ f(x; θ)` is
twice continuously differentiable, and `∫ f(x; θ) dx` can be differentiated twice under the
integral sign.

In Lean: the integral is the one for the measure `ν`, which is a counting measure for a mass
function. -/
structure MleRegular (ν : Measure 𝒳) (f : ℝ → 𝒳 → ℝ) (Θ : Set ℝ) : Prop where
  isOpen : IsOpen Θ
  ordConnected : Θ.OrdConnected
  density : ∀ θ ∈ Θ, MleDensity ν (f θ)
  support : ∀ θ ∈ Θ, ∀ η ∈ Θ, ∀ x, f θ x = 0 → f η x = 0
  contDiff : ∀ x, ContDiffOn ℝ 2 (fun θ => f θ x) Θ
  deriv_integral : ∀ θ ∈ Θ, Integrable (fun x => deriv (fun η => f η x) θ) ν ∧
    HasDerivAt (fun η => ∫ x, f η x ∂ν) (∫ x, deriv (fun η => f η x) θ ∂ν) θ
  deriv2_integral : ∀ θ ∈ Θ, Integrable (fun x => deriv (deriv fun η => f η x) θ) ν ∧
    HasDerivAt (fun η => ∫ x, deriv (fun ξ => f ξ x) η ∂ν)
      (∫ x, deriv (deriv fun η => f η x) θ ∂ν) θ

namespace MleRegular

theorem hasDeriv (h : MleRegular ν f Θ) (hθ : θ ∈ Θ) (x : 𝒳) :
    HasDerivAt (fun η => f η x) (mleScore f θ x * f θ x) θ := by
  have hd : DifferentiableAt ℝ (fun η => f η x) θ :=
    ((h.contDiff x).differentiableOn (by norm_num)).differentiableAt (h.isOpen.mem_nhds hθ)
  by_cases h0 : f θ x = 0
  · have h1 : (fun η => f η x) =ᶠ[𝓝 θ] fun _ => 0 := by
      filter_upwards [h.isOpen.mem_nhds hθ] with η hη using h.support θ hθ η hη x h0
    rw [h0, mul_zero]
    exact (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq h1
  · have e : mleScore f θ x = deriv (fun η => f η x) θ / f θ x := (hd.hasDerivAt.log h0).deriv
    rw [e, div_mul_cancel₀ _ h0]
    exact hd.hasDerivAt

theorem mul_score (h : MleRegular ν f Θ) (hθ : θ ∈ Θ) (x : 𝒳) :
    f θ x * mleScore f θ x = deriv (fun η => f η x) θ := by
  rw [(h.hasDeriv hθ x).deriv, mul_comm]

theorem integral_deriv (h : MleRegular ν f Θ) (hθ : θ ∈ Θ) :
    ∫ x, deriv (fun η => f η x) θ ∂ν = 0 := by
  have h2 : (fun η => ∫ x, f η x ∂ν) =ᶠ[𝓝 θ] fun _ => 1 := by
    filter_upwards [h.isOpen.mem_nhds hθ] with η hη using (h.density η hη).integral_eq_one
  exact (h.deriv_integral θ hθ).2.unique
    ((hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq h2)

theorem integral_deriv2 (h : MleRegular ν f Θ) (hθ : θ ∈ Θ) :
    ∫ x, deriv (deriv fun η => f η x) θ ∂ν = 0 := by
  have h2 : (fun η => ∫ x, deriv (fun ξ => f ξ x) η ∂ν) =ᶠ[𝓝 θ] fun _ => 0 := by
    filter_upwards [h.isOpen.mem_nhds hθ] with η hη using h.integral_deriv hη
  exact (h.deriv2_integral θ hθ).2.unique
    ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq h2)

theorem mul_deriv2_log (h : MleRegular ν f Θ) (hθ : θ ∈ Θ) (x : 𝒳) :
    f θ x * deriv (deriv fun η => Real.log (f η x)) θ =
      deriv (deriv fun η => f η x) θ - f θ x * mleScore f θ x ^ 2 := by
  by_cases h0 : f θ x = 0
  · have h1 : (fun η => f η x) =ᶠ[𝓝 θ] fun _ => 0 := by
      filter_upwards [h.isOpen.mem_nhds hθ] with η hη using h.support θ hθ η hη x h0
    rw [h0, h1.deriv.deriv_eq]
    simp
  · have hne : ∀ η ∈ Θ, f η x ≠ 0 := fun η hη h1 => h0 (h.support η hη θ hθ x h1)
    have hc : ContDiffOn ℝ (1 + 1) (fun η => f η x) Θ := by
      rw [one_add_one_eq_two]
      exact h.contDiff x
    obtain ⟨hd, -, hd2⟩ := (contDiffOn_succ_iff_deriv_of_isOpen h.isOpen).1 hc
    have hda : ∀ η ∈ Θ, HasDerivAt (fun η => f η x) (deriv (fun η => f η x) η) η :=
      fun η hη => (hd.differentiableAt (h.isOpen.mem_nhds hη)).hasDerivAt
    have hdb : HasDerivAt (deriv fun η => f η x) (deriv (deriv fun η => f η x) θ) θ :=
      ((hd2.differentiableOn (by norm_num)).differentiableAt (h.isOpen.mem_nhds hθ)).hasDerivAt
    have h1 : (deriv fun η => Real.log (f η x)) =ᶠ[𝓝 θ]
        fun η => deriv (fun η => f η x) η / f η x := by
      filter_upwards [h.isOpen.mem_nhds hθ] with η hη
        using ((hda η hη).log (hne η hη)).deriv
    have e : mleScore f θ x = deriv (fun η => f η x) θ / f θ x := h1.eq_of_nhds
    rw [h1.deriv_eq, (hdb.fun_div (hda θ hθ) h0).deriv, e]
    field_simp

/-- The score is integrable, with the mean 0. -/
theorem score_mean (h : MleRegular ν f Θ) (hθ : θ ∈ Θ) :
    Integrable (mleScore f θ) (mleLaw ν (f θ)) ∧ ∫ x, mleScore f θ x ∂mleLaw ν (f θ) = 0 := by
  have hd := h.density θ hθ
  rw [mle_integrable_iff hd.meas hd.nonneg, mle_integral hd.meas hd.nonneg]
  simp only [h.mul_score hθ]
  exact ⟨(h.deriv_integral θ hθ).1, h.integral_deriv hθ⟩

/-- A score with a positive information is square integrable, since the integral of a function
that is not integrable is 0 in Lean. -/
theorem score_memLp (h : MleRegular ν f Θ) (hθ : θ ∈ Θ)
    (hI : 0 < mleFisher (fun θ => mleLaw ν (f θ)) f θ) :
    MemLp (mleScore f θ) 2 (mleLaw ν (f θ)) := by
  refine (memLp_two_iff_integrable_sq (h.score_mean hθ).1.aestronglyMeasurable).2 ?_
  by_contra hi
  rw [mleFisher, integral_undef hi] at hI
  exact lt_irrefl _ hI

theorem score_variance (h : MleRegular ν f Θ) (hθ : θ ∈ Θ) :
    Var[mleScore f θ; mleLaw ν (f θ)] = mleFisher (fun θ => mleLaw ν (f θ)) f θ :=
  variance_of_integral_eq_zero (h.score_mean hθ).1.aestronglyMeasurable.aemeasurable
    (h.score_mean hθ).2

end MleRegular

/-- Under the regularity conditions, `E_θ S(θ; X) = 0` for every `θ ∈ Θ`.

In Lean: also that the score is integrable under `P_θ`. -/
@[book "prop:mle-score-mean-zero"]
theorem mle_score_mean_zero (h : MleRegular ν f Θ) :
    ∀ θ ∈ Θ, Integrable (mleScore f θ) (mleLaw ν (f θ)) ∧
      ∫ x, mleScore f θ x ∂mleLaw ν (f θ) = 0 :=
  fun _ hθ => h.score_mean hθ

/-- Under the regularity conditions, `I(θ) = -E_θ[∂²/∂θ² ln f(X; θ)]`.

In Lean: `mleFisher` is `E_θ[S(θ; X)²]`. When this integral is infinite, both sides are 0 by
the rule of Lean for an integral that does not exist. -/
@[book "thm:mle-information-identity"]
theorem mle_information_identity (h : MleRegular ν f Θ) (hθ : θ ∈ Θ) :
    mleFisher (fun θ => mleLaw ν (f θ)) f θ =
      -∫ x, deriv (deriv fun η => Real.log (f η x)) θ ∂mleLaw ν (f θ) := by
  have hd := h.density θ hθ
  rw [mleFisher, mle_integral hd.meas hd.nonneg, mle_integral hd.meas hd.nonneg]
  simp only [h.mul_deriv2_log hθ]
  have h2 := (h.deriv2_integral θ hθ).1
  by_cases hi : Integrable (fun x => f θ x * mleScore f θ x ^ 2) ν
  · rw [integral_sub h2 hi, h.integral_deriv2 hθ, zero_sub, neg_neg]
  · rw [integral_undef hi, integral_undef, neg_zero]
    exact fun h3 => hi ((h2.sub h3).congr
      (ae_of_all _ fun x => by simp only [Pi.sub_apply, sub_sub_cancel]))

/-- For an i.i.d. sample, `I_n(θ) = n I(θ)`.

In Lean: under the regularity conditions, for a score that is square integrable, that is, for a
finite information `I(θ)`. -/
@[book "prop:mle-information-additive"]
theorem mle_information_additive (h : MleRegular ν f Θ) (hθ : θ ∈ Θ)
    (hS : MemLp (mleScore f θ) 2 (mleLaw ν (f θ))) :
    mleFisherSample (fun θ => Measure.pi fun _ : Fin n => mleLaw ν (f θ)) f θ =
      n * mleFisher (fun θ => mleLaw ν (f θ)) f θ := by
  have := (h.density θ hθ).isProb
  have e := variance_sum_pi (μ := fun _ : Fin n => mleLaw ν (f θ))
    (X := fun _ => mleScore f θ) fun _ => hS
  have e1 : (fun x : Fin n → 𝒳 => mleScoreSample f x θ) =
      ∑ i, fun x : Fin n → 𝒳 => mleScore f θ (x i) := by
    funext x
    rw [mleScoreSample, Finset.sum_apply]
  rw [mleFisherSample, e1]
  refine e.trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, h.score_variance hθ]

theorem mle_prod_deriv {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {S : ι → ℝ}
    (h : ∀ i, HasDerivAt (F i) (S i * F i θ) θ) :
    HasDerivAt (fun η => ∏ i ∈ s, F i η) ((∑ i ∈ s, S i) * ∏ i ∈ s, F i θ) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const θ (1 : ℝ)
  | insert a s ha ih =>
    simp only [prod_insert ha, sum_insert ha]
    exact ((h a).fun_mul ih).congr_deriv (by ring)

theorem MleRegular.lik_deriv (h : MleRegular ν f Θ) (hθ : θ ∈ Θ) (x : Fin n → 𝒳) :
    HasDerivAt (mleLik f x) (mleScoreSample f x θ * mleLik f x θ) θ :=
  mle_prod_deriv univ (F := fun i η => f η (x i)) fun i => h.hasDeriv hθ (x i)

theorem MleRegular.sample_score (h : MleRegular ν f Θ) (hθ : θ ∈ Θ)
    (hS : MemLp (mleScore f θ) 2 (mleLaw ν (f θ))) :
    MemLp (fun x : Fin n → 𝒳 => mleScoreSample f x θ) 2
        (Measure.pi fun _ => mleLaw ν (f θ)) ∧
      ∫ x : Fin n → 𝒳, mleScoreSample f x θ ∂(Measure.pi fun _ => mleLaw ν (f θ)) = 0 := by
  have := (h.density θ hθ).isProb
  have h1 : ∀ i : Fin n, MemLp (fun x : Fin n → 𝒳 => mleScore f θ (x i)) 2
      (Measure.pi fun _ => mleLaw ν (f θ)) := fun i =>
    hS.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => mleLaw ν (f θ)) i)
  have h2 : ∀ i : Fin n,
      ∫ x : Fin n → 𝒳, mleScore f θ (x i) ∂(Measure.pi fun _ => mleLaw ν (f θ)) = 0 := by
    intro i
    have hp := measurePreserving_eval (fun _ : Fin n => mleLaw ν (f θ)) i
    have h3 := integral_map (μ := Measure.pi fun _ : Fin n => mleLaw ν (f θ))
      (φ := Function.eval i) (f := mleScore f θ) hp.measurable.aemeasurable
      (by rw [hp.map_eq]; exact hS.aestronglyMeasurable)
    rw [hp.map_eq, (h.score_mean hθ).2] at h3
    exact h3.symm
  constructor
  · exact memLp_finsetSum _ fun i _ => h1 i
  · simp only [mleScoreSample]
    rw [integral_finsetSum _ fun i _ => (h1 i).integrable one_le_two]
    simp only [h2, sum_const_zero]

/-- The covariance of an unbiased estimator of `g(θ)` and the score is `g'(θ)`. -/
theorem mle_cov_score [SigmaFinite ν] (h : MleRegular ν f Θ) (hθ : θ ∈ Θ)
    (hS : MemLp (mleScore f θ) 2 (mleLaw ν (f θ))) {t : (Fin n → 𝒳) → ℝ} {g : ℝ → ℝ}
    (ht : MemLp t 2 (Measure.pi fun _ => mleLaw ν (f θ)))
    (hg : ∀ η ∈ Θ, ∫ x, t x ∂(Measure.pi fun _ => mleLaw ν (f η)) = g η)
    (hd : HasDerivAt (fun η => ∫ x, t x * mleLik f x η ∂(Measure.pi fun _ => ν))
      (∫ x, t x * deriv (mleLik f x) θ ∂(Measure.pi fun _ => ν)) θ) :
    HasDerivAt g (cov[t, fun x => mleScoreSample f x θ;
      Measure.pi fun _ => mleLaw ν (f θ)]) θ := by
  have := (h.density θ hθ).isProb
  obtain ⟨h1, h2⟩ := h.sample_score (n := n) hθ hS
  have e : cov[t, fun x => mleScoreSample f x θ; Measure.pi fun _ => mleLaw ν (f θ)] =
      ∫ x, t x * deriv (mleLik f x) θ ∂(Measure.pi fun _ => ν) := by
    rw [covariance_eq_sub ht h1, h2, mul_zero, sub_zero, mle_pi_law (h.density θ hθ),
      mle_integral ((h.density θ hθ).pi n).meas ((h.density θ hθ).pi n).nonneg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [(h.lik_deriv hθ x).deriv, Pi.mul_apply, mleLik]
    ring
  rw [e]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [h.isOpen.mem_nhds hθ] with η hη
  rw [← hg η hη, mle_pi_law (h.density η hη),
    mle_integral ((h.density η hη).pi n).meas ((h.density η hη).pi n).nonneg]
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

theorem mle_var_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (a : ℝ) :
    Var[X - a • Y; μ] = Var[X; μ] - 2 * a * cov[X, Y; μ] + a ^ 2 * Var[Y; μ] := by
  rw [variance_sub hX (hY.const_smul a), covariance_smul_right, variance_smul]
  ring

/-- Assume the regularity conditions, with `0 < I(θ) < ∞`. Let `T = t(X_1, ..., X_n)` be an
unbiased estimator of `g(θ)` with `Var_θ T < ∞`, and assume that
`d/dθ ∫ t(x) f_n(x; θ) dx = ∫ t(x) ∂/∂θ f_n(x; θ) dx`, where `f_n` is the joint density of the
sample. Then `g` is differentiable, and `Var_θ T ≥ g'(θ)² / (n I(θ))` for every `θ ∈ Θ`.

In Lean: at one point `θ` of `Θ`. The condition `0 < mleFisher` contains `I(θ) < ∞`, because an
infinite integral has the value 0 in Lean. -/
@[book "thm:mle-cramer-rao"]
theorem mle_cramer_rao [SigmaFinite ν] (h : MleRegular ν f Θ) (hθ : θ ∈ Θ)
    (hI : 0 < mleFisher (fun θ => mleLaw ν (f θ)) f θ) {t : (Fin n → 𝒳) → ℝ} {g : ℝ → ℝ}
    (ht : MemLp t 2 (Measure.pi fun _ => mleLaw ν (f θ)))
    (hg : ∀ η ∈ Θ, ∫ x, t x ∂(Measure.pi fun _ => mleLaw ν (f η)) = g η)
    (hd : HasDerivAt (fun η => ∫ x, t x * mleLik f x η ∂(Measure.pi fun _ => ν))
      (∫ x, t x * deriv (mleLik f x) θ ∂(Measure.pi fun _ => ν)) θ) :
    DifferentiableAt ℝ g θ ∧
      deriv g θ ^ 2 / (n * mleFisher (fun θ => mleLaw ν (f θ)) f θ) ≤
        Var[t; Measure.pi fun _ => mleLaw ν (f θ)] := by
  have := (h.density θ hθ).isProb
  have hS := h.score_memLp hθ hI
  have h1 := mle_cov_score h hθ hS ht hg hd
  refine ⟨h1.differentiableAt, ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have h0 : (n : ℝ) = 0 := by rw [hn, Nat.cast_zero]
    rw [h0, zero_mul, div_zero]
    exact variance_nonneg _ _
  have hV : 0 < (n : ℝ) * mleFisher (fun θ => mleLaw ν (f θ)) f θ :=
    mul_pos (Nat.cast_pos.2 hn) hI
  have h2 := mle_var_sub ht (h.sample_score (n := n) hθ hS).1
    (deriv g θ / (n * mleFisher (fun θ => mleLaw ν (f θ)) f θ))
  have h3 := mle_information_additive (n := n) h hθ hS
  rw [mleFisherSample] at h3
  rw [← h1.deriv, h3] at h2
  have h4 := variance_nonneg (t - (deriv g θ / (n * mleFisher (fun θ => mleLaw ν (f θ)) f θ)) •
    fun x => mleScoreSample f x θ) (Measure.pi fun _ => mleLaw ν (f θ))
  rw [h2] at h4
  have h5 : ∀ c V : ℝ, 0 < V → 2 * (c / V) * c - (c / V) ^ 2 * V = c ^ 2 / V := by
    intro c V hV
    field_simp
    ring
  linarith [h5 (deriv g θ) _ hV]

/-- Under the assumptions of the bound of Cramér and Rao, with `g'(θ) ≠ 0`, an unbiased
estimator `T` of `g(θ)` is efficient if and only if there is a function `a(θ) ≠ 0` with
`S_n(θ) = a(θ) (T - g(θ))` with probability 1, for every `θ`. If this holds, the model is an
exponential family with the sufficient statistic `T`.

In Lean: the first sentence, for a sample that is not empty. The variance of `T` is equal to the
bound at every point of `Θ`.

Partial: That the model is then an exponential family with the sufficient statistic `T` is left
out. -/
@[book "cor:mle-efficiency"]
theorem mle_efficiency [SigmaFinite ν] (hn : 0 < n) (h : MleRegular ν f Θ)
    (hI : ∀ θ ∈ Θ, 0 < mleFisher (fun θ => mleLaw ν (f θ)) f θ) {t : (Fin n → 𝒳) → ℝ}
    {g : ℝ → ℝ} (ht : ∀ θ ∈ Θ, MemLp t 2 (Measure.pi fun _ => mleLaw ν (f θ)))
    (hg : ∀ θ ∈ Θ, ∫ x, t x ∂(Measure.pi fun _ => mleLaw ν (f θ)) = g θ)
    (hd : ∀ θ ∈ Θ, HasDerivAt (fun η => ∫ x, t x * mleLik f x η ∂(Measure.pi fun _ => ν))
      (∫ x, t x * deriv (mleLik f x) θ ∂(Measure.pi fun _ => ν)) θ)
    (hg' : ∀ θ ∈ Θ, deriv g θ ≠ 0) :
    (∀ θ ∈ Θ, Var[t; Measure.pi fun _ => mleLaw ν (f θ)] =
        deriv g θ ^ 2 / (n * mleFisher (fun θ => mleLaw ν (f θ)) f θ)) ↔
      ∃ a : ℝ → ℝ, ∀ θ ∈ Θ, a θ ≠ 0 ∧ ∀ᵐ x ∂(Measure.pi fun _ => mleLaw ν (f θ)),
        mleScoreSample f x θ = a θ * (t x - g θ) := by
  constructor
  · intro heff
    refine ⟨fun θ => n * mleFisher (fun θ => mleLaw ν (f θ)) f θ / deriv g θ, fun θ hθ => ?_⟩
    have := (h.density θ hθ).isProb
    have hS := h.score_memLp hθ (hI θ hθ)
    have hV : 0 < (n : ℝ) * mleFisher (fun θ => mleLaw ν (f θ)) f θ :=
      mul_pos (Nat.cast_pos.2 hn) (hI θ hθ)
    refine ⟨div_ne_zero hV.ne' (hg' θ hθ), ?_⟩
    obtain ⟨hs1, hs2⟩ := h.sample_score (n := n) hθ hS
    have h1 := mle_cov_score h hθ hS (ht θ hθ) hg (hd θ hθ)
    have h2 := mle_var_sub (ht θ hθ) hs1
      (deriv g θ / (n * mleFisher (fun θ => mleLaw ν (f θ)) f θ))
    have h3 := mle_information_additive (n := n) h hθ hS
    rw [mleFisherSample] at h3
    rw [← h1.deriv, h3, heff θ hθ] at h2
    beta_reduce
    generalize (n : ℝ) * mleFisher (fun θ => mleLaw ν (f θ)) f θ = V at h2 hV ⊢
    have h4 : deriv g θ ^ 2 / V - 2 * (deriv g θ / V) * deriv g θ +
        (deriv g θ / V) ^ 2 * V = 0 := by
      field_simp
      ring
    rw [h4] at h2
    have h5 := ae_eq_integral_of_variance_eq_zero
      ((ht θ hθ).sub (hs1.const_smul (deriv g θ / V))) h2
    have h6 : ∫ x, (t - (deriv g θ / V) • fun x => mleScoreSample f x θ : (Fin n → 𝒳) → ℝ) x
        ∂(Measure.pi fun _ => mleLaw ν (f θ)) = g θ := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_sub ((ht θ hθ).integrable one_le_two)
        ((hs1.integrable one_le_two).const_mul _), integral_const_mul, hs2, mul_zero, sub_zero,
        hg θ hθ]
    rw [h6] at h5
    filter_upwards [h5] with x hx
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx
    rw [← hx, sub_sub_cancel]
    have := hg' θ hθ
    have := hV.ne'
    field_simp
  · rintro ⟨a, ha⟩ θ hθ
    have := (h.density θ hθ).isProb
    obtain ⟨ha0, hae⟩ := ha θ hθ
    have hS := h.score_memLp hθ (hI θ hθ)
    obtain ⟨hs1, -⟩ := h.sample_score (n := n) hθ hS
    have h1 := mle_cov_score h hθ hS (ht θ hθ) hg (hd θ hθ)
    have h3 := mle_information_additive (n := n) h hθ hS
    rw [mleFisherSample] at h3
    have e : (fun x => mleScoreSample f x θ) =ᵐ[Measure.pi fun _ => mleLaw ν (f θ)]
        a θ • fun x => t x - g θ := by
      filter_upwards [hae] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
    have h4 : (n : ℝ) * mleFisher (fun θ => mleLaw ν (f θ)) f θ =
        a θ ^ 2 * Var[t; Measure.pi fun _ => mleLaw ν (f θ)] := by
      rw [← h3, variance_congr e, variance_smul, variance_sub_const (ht θ hθ).aestronglyMeasurable]
    have h5 : deriv g θ = a θ * Var[t; Measure.pi fun _ => mleLaw ν (f θ)] := by
      have h6 := mle_var_sub (ht θ hθ) hs1 (a θ)⁻¹
      have h7 : t - (a θ)⁻¹ • (fun x => mleScoreSample f x θ)
          =ᵐ[Measure.pi fun _ => mleLaw ν (f θ)] fun _ => g θ := by
        filter_upwards [hae] with x hx
        rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx, inv_mul_cancel_left₀ ha0,
          sub_sub_cancel]
      have h10 : Var[fun _ => g θ; Measure.pi fun _ : Fin n => mleLaw ν (f θ)] = 0 := by
        simp [variance, evariance]
      rw [variance_congr h7, h10, ← h1.deriv, h3, h4] at h6
      field_simp at h6
      linarith
    have h8 : Var[t; Measure.pi fun _ => mleLaw ν (f θ)] ≠ 0 := by
      intro h9
      rw [h9, mul_zero] at h5
      exact hg' θ hθ h5
    rw [h4, h5]
    field_simp

end CramerRao

/-! ### One-parameter exponential families -/

section ExpFamily

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳} {n : ℕ} {h T : 𝒳 → ℝ} {A : ℝ → ℝ}
  {N : Set ℝ} {η : ℝ}

/-- The density `f(x; η) = h(x) exp(η T(x) - A(η))` of a one-parameter exponential family in
natural form. -/
def mleExpDensity (h T : 𝒳 → ℝ) (A : ℝ → ℝ) (η : ℝ) (x : 𝒳) : ℝ :=
  h x * Real.exp (η * T x - A η)

/-- The functions `f(x; η) = h(x) exp(η T(x) - A(η))` are probability densities for `η` in the
open interval `N`. -/
structure MleExpFamily (ν : Measure 𝒳) (h T : 𝒳 → ℝ) (A : ℝ → ℝ) (N : Set ℝ) : Prop where
  meas_h : Measurable h
  nonneg_h : ∀ x, 0 ≤ h x
  meas_T : Measurable T
  isOpen : IsOpen N
  convex : Convex ℝ N
  integral_eq_one : ∀ η ∈ N, ∫ x, mleExpDensity h T A η x ∂ν = 1

namespace MleExpFamily

theorem cgf_eq (H : MleExpFamily ν h T A N) (hη : η ∈ N) :
    η ∈ integrableExpSet T (mleLaw ν h) ∧ mgf T (mleLaw ν h) η = Real.exp (A η) ∧
      A η = cgf T (mleLaw ν h) η := by
  have e : ∀ x, mleExpDensity h T A η x * Real.exp (A η) = h x * Real.exp (η * T x) := fun x => by
    rw [mleExpDensity, mul_assoc, ← Real.exp_add, sub_add_cancel]
  have h1 := mle_integrable_of_one (H.integral_eq_one η hη)
  have h2 : mgf T (mleLaw ν h) η = Real.exp (A η) := by
    rw [mgf, mle_integral H.meas_h H.nonneg_h]
    simp only [← e]
    rw [integral_mul_const, H.integral_eq_one η hη, one_mul]
  refine ⟨(mle_integrable_iff H.meas_h H.nonneg_h _).2 ?_, h2, ?_⟩
  · exact (h1.mul_const (Real.exp (A η))).congr (ae_of_all _ e)
  · rw [cgf, h2, Real.log_exp]

theorem mem_interior (H : MleExpFamily ν h T A N) (hη : η ∈ N) :
    η ∈ interior (integrableExpSet T (mleLaw ν h)) :=
  interior_maximal (fun _ hx => (H.cgf_eq hx).1) H.isOpen hη

theorem eventually_eq (H : MleExpFamily ν h T A N) (hη : η ∈ N) :
    A =ᶠ[𝓝 η] cgf T (mleLaw ν h) := by
  filter_upwards [H.isOpen.mem_nhds hη] with x hx using (H.cgf_eq hx).2.2

theorem law_eq (H : MleExpFamily ν h T A N) (hη : η ∈ N) :
    mleLaw ν (mleExpDensity h T A η) = (mleLaw ν h).tilted fun x => η * T x := by
  have h1 : ∫ x, Real.exp (η * T x) ∂mleLaw ν h = Real.exp (A η) := (H.cgf_eq hη).2.1
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (η * T x) / Real.exp (A η)) :=
    (((H.meas_T.const_mul η).exp).div_const _).ennreal_ofReal
  rw [Measure.tilted, h1]
  conv_rhs => rw [mleLaw, ← withDensity_mul _ H.meas_h.ennreal_ofReal hm]
  rw [mleLaw]
  congr 1
  funext x
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (H.nonneg_h x), ← Real.exp_sub, mleExpDensity]

theorem density (H : MleExpFamily ν h T A N) (hη : η ∈ N) :
    MleDensity ν (mleExpDensity h T A η) where
  meas := H.meas_h.mul ((H.meas_T.const_mul η).sub_const _).exp
  nonneg x := mul_nonneg (H.nonneg_h x) (Real.exp_pos _).le
  integral_eq_one := H.integral_eq_one η hη

theorem differentiable (H : MleExpFamily ν h T A N) (hη : η ∈ N) :
    DifferentiableAt ℝ A η ∧ DifferentiableAt ℝ (deriv A) η := by
  have h1 := analyticAt_cgf (H.mem_interior hη)
  exact ⟨h1.differentiableAt.congr_of_eventuallyEq (H.eventually_eq hη),
    h1.deriv.differentiableAt.congr_of_eventuallyEq (H.eventually_eq hη).deriv⟩

/-- `A'(η)` is the mean of `T`. -/
theorem deriv_eq (H : MleExpFamily ν h T A N) (hη : η ∈ N) :
    deriv A η = ∫ x, T x ∂mleLaw ν (mleExpDensity h T A η) := by
  rw [(H.eventually_eq hη).deriv_eq, H.law_eq hη,
    ← integral_tilted_mul_self (H.mem_interior hη)]

/-- `A''(η)` is the variance of `T`. -/
theorem deriv2_eq (H : MleExpFamily ν h T A N) (hη : η ∈ N) :
    deriv (deriv A) η = Var[T; mleLaw ν (mleExpDensity h T A η)] := by
  rw [(H.eventually_eq hη).deriv.deriv_eq, H.law_eq hη, variance_tilted_mul (H.mem_interior hη),
    iteratedDeriv_succ, iteratedDeriv_one]

theorem convexOn (H : MleExpFamily ν h T A N) : ConvexOn ℝ N A := by
  refine convexOn_of_deriv2_nonneg H.convex
    (fun η hη => (H.differentiable hη).1.continuousAt.continuousWithinAt)
    (fun η hη => (H.differentiable (interior_subset hη)).1.differentiableWithinAt)
    (fun η hη => (H.differentiable (interior_subset hη)).2.differentiableWithinAt) fun η hη => ?_
  exact (variance_nonneg _ _).trans (H.deriv2_eq (interior_subset hη)).ge

end MleExpFamily

/-- Let `f(x; η) = h(x) exp(η T(x) - A(η))` be a one-parameter family in natural form, and let
`η` be an interior point of the natural parameter space. Then `T` has a moment generating
function near 0, and `E_η T = A'(η)`, `Var_η T = A''(η)`. In particular `A` is convex on the
interior of the natural parameter space.

In Lean: `N` is the interior of the natural parameter space, or any open interval in it, and `f`
is a density for a measure `ν`. The first part says that `0` is an interior point of the set of
`s` for which `e^{sT}` is integrable under `P_η`. -/
@[book "prop:pest-expfam-moments"]
theorem mle_pest_expfam_moments (H : MleExpFamily ν h T A N) :
    (∀ η ∈ N,
      0 ∈ interior (integrableExpSet T (mleLaw ν (mleExpDensity h T A η))) ∧
        ∫ x, T x ∂mleLaw ν (mleExpDensity h T A η) = deriv A η ∧
        Var[T; mleLaw ν (mleExpDensity h T A η)] = deriv (deriv A) η) ∧
      ConvexOn ℝ N A := by
  refine ⟨fun η hη => ⟨?_, (H.deriv_eq hη).symm, (H.deriv2_eq hη).symm⟩, H.convexOn⟩
  have hc : Continuous fun s : ℝ => η + s := by fun_prop
  refine interior_maximal (t := (fun s : ℝ => η + s) ⁻¹' N) (fun s hs => ?_)
    (H.isOpen.preimage hc)
    (show (0 : ℝ) ∈ (fun s : ℝ => η + s) ⁻¹' N by simpa using hη)
  have hd := H.density hη
  refine (mle_integrable_iff hd.meas hd.nonneg _).2 ?_
  refine ((H.density hs).integrable.mul_const (Real.exp (A (η + s) - A η))).congr
    (ae_of_all _ fun x => ?_)
  simp only [mleExpDensity]
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

omit [MeasurableSpace 𝒳] in
theorem mle_expfam_loglik {x : Fin n → 𝒳} (hx : ∀ i, 0 < h (x i)) (η : ℝ) :
    ∑ i, Real.log (mleExpDensity h T A η (x i)) =
      ∑ i, Real.log (h (x i)) + η * ∑ i, T (x i) - n * A η := by
  simp only [mleExpDensity, Real.log_mul (hx _).ne' (Real.exp_ne_zero _), Real.log_exp]
  rw [sum_add_distrib, sum_sub_distrib, mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, add_sub_assoc]

/-- Let `f(x; η) = h(x) exp(η T(x) - A(η))` be a one-parameter family in natural form, with the
natural parameter space an open interval `N`. For a sample `x_1, ..., x_n`, the log-likelihood
`ℓ_n` is concave on `N`. A point `η̂ ∈ N` is an MLE if and only if `A'(η̂) = (1/n) ∑ T(x_i)`,
that is, if the mean of `T` under `η̂` equals the sample mean of `T`.

In Lean: `N` is any open interval on which the functions `f(·; η)` are densities, and the
sample has `h(x_i) > 0` for all `i`, so that the likelihood is positive. -/
@[book "prop:mle-expfam"]
theorem mle_expfam (H : MleExpFamily ν h T A N) (hn : 0 < n) {x : Fin n → 𝒳}
    (hx : ∀ i, 0 < h (x i)) :
    ConcaveOn ℝ N (fun η => ∑ i, Real.log (mleExpDensity h T A η (x i))) ∧
      ∀ η ∈ N, (IsMaxOn (mleLik (mleExpDensity h T A) x) N η ↔
          deriv A η = (∑ i, T (x i)) / n) ∧
        (IsMaxOn (mleLik (mleExpDensity h T A) x) N η ↔
          ∫ y, T y ∂mleLaw ν (mleExpDensity h T A η) = (∑ i, T (x i)) / n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hc : ConcaveOn ℝ N fun η => ∑ i, Real.log (mleExpDensity h T A η (x i)) := by
    refine ⟨H.convex, fun a ha b hb s t hs ht hst => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (H.convexOn.2 ha hb hs ht hst) (Nat.cast_nonneg (α := ℝ) n)
    obtain rfl : t = 1 - s := by linarith
    simp only [mle_expfam_loglik hx, smul_eq_mul] at h1 ⊢
    linarith
  have hl : ∀ η, mleLik (mleExpDensity h T A) x η =
      Real.exp (∑ i, Real.log (mleExpDensity h T A η (x i))) := fun η =>
    mle_lik_exp fun i => mul_pos (hx i) (Real.exp_pos _)
  have hmax : ∀ η, IsMaxOn (mleLik (mleExpDensity h T A) x) N η ↔
      IsMaxOn (fun η => ∑ i, Real.log (mleExpDensity h T A η (x i))) N η := fun η => by
    simp only [isMaxOn_iff, hl, Real.exp_le_exp]
  have key : ∀ η ∈ N, (IsMaxOn (mleLik (mleExpDensity h T A) x) N η ↔
      deriv A η = (∑ i, T (x i)) / n) := by
    intro η hη
    have hd : HasDerivAt (fun η => ∑ i, Real.log (mleExpDensity h T A η (x i)))
        (∑ i, T (x i) - n * deriv A η) η := by
      simp only [mle_expfam_loglik hx]
      exact ((((hasDerivAt_id η).mul_const _).const_add _).fun_sub
        ((H.differentiable hη).1.hasDerivAt.const_mul _)).congr_deriv (by rw [one_mul])
    rw [hmax, eq_div_iff hn0]
    constructor
    · intro hm
      have h1 := (hm.isLocalMax (H.isOpen.mem_nhds hη)).hasDerivAt_eq_zero hd
      linarith
    · intro he
      have h0 : -(∑ i, T (x i) - n * deriv A η) = 0 := by linarith
      have h1 : derivWithin (-fun η => ∑ i, Real.log (mleExpDensity h T A η (x i)))
          (Set.Ioi η) η = 0 :=
        (hd.neg.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi η)).trans h0
      have h2 := hc.neg.isMinOn_of_rightDeriv_eq_zero
        (by rwa [H.isOpen.interior_eq]) h1
      refine isMaxOn_iff.2 fun ξ hξ => ?_
      have h3 := isMinOn_iff.1 h2 ξ hξ
      simpa only [Pi.neg_apply, neg_le_neg_iff] using h3
  exact ⟨hc, fun η hη => ⟨key η hη, by rw [← H.deriv_eq hη]; exact key η hη⟩⟩

/-- In a one-parameter exponential family in natural form, `-ℓ_n''(η) = I_n(η)` for every
sample and every `η`. So Fisher scoring and Newton's method take the same steps.

In Lean: the first sentence, for a sample with `h(x_i) > 0` for all `i`. The step of Newton's
method is `-ℓ_n'(η) / ℓ_n''(η)` and the step of Fisher scoring is `ℓ_n'(η) / I_n(η)`, so the
second sentence is the same equality. -/
@[book "prop:mle-fisher-scoring"]
theorem mle_fisher_scoring (H : MleExpFamily ν h T A N) (hη : η ∈ N) {x : Fin n → 𝒳}
    (hx : ∀ i, 0 < h (x i)) :
    mleObsInfo (mleExpDensity h T A) x η =
      mleFisherSample (fun η => Measure.pi fun _ : Fin n => mleLaw ν (mleExpDensity h T A η))
        (mleExpDensity h T A) η := by
  have := (H.density hη).isProb
  have h1 : (deriv fun θ => ∑ i, Real.log (mleExpDensity h T A θ (x i))) =ᶠ[𝓝 η]
      fun θ => ∑ i, T (x i) - n * deriv A θ := by
    filter_upwards [H.isOpen.mem_nhds hη] with θ hθ
    simp only [mle_expfam_loglik hx]
    exact (((((hasDerivAt_id θ).mul_const _).const_add _).fun_sub
      ((H.differentiable hθ).1.hasDerivAt.const_mul _)).congr_deriv (by rw [one_mul])).deriv
  have h2 : mleObsInfo (mleExpDensity h T A) x η =
      n * Var[T; mleLaw ν (mleExpDensity h T A η)] := by
    rw [mleObsInfo, h1.deriv_eq,
      (((H.differentiable hη).2.hasDerivAt.const_mul (n : ℝ)).const_sub _).deriv, neg_neg,
      H.deriv2_eq hη]
  have hT : MemLp T 2 (mleLaw ν (mleExpDensity h T A η)) := by
    rw [H.law_eq hη]
    exact memLp_tilted_mul (H.mem_interior hη) 2
  have h3 : mleScore (mleExpDensity h T A) η
      =ᵐ[mleLaw ν (mleExpDensity h T A η)] fun y => T y - deriv A η := by
    filter_upwards [mle_law_pos (ν := ν) (H.density hη).meas] with y hy
    have hy0 : h y ≠ 0 := fun h0 => by
      rw [mleExpDensity, h0, zero_mul] at hy
      exact lt_irrefl _ hy
    simp only [mleScore, mleExpDensity, Real.log_mul hy0 (Real.exp_ne_zero _), Real.log_exp]
    exact ((((hasDerivAt_id η).mul_const _).fun_sub
      (H.differentiable hη).1.hasDerivAt).const_add _).deriv.trans (by rw [one_mul])
  have h4 : MemLp (mleScore (mleExpDensity h T A) η) 2 (mleLaw ν (mleExpDensity h T A η)) :=
    (memLp_congr_ae h3).2 (hT.sub (memLp_const _))
  have e := variance_sum_pi (μ := fun _ : Fin n => mleLaw ν (mleExpDensity h T A η))
    (X := fun _ => mleScore (mleExpDensity h T A) η) fun _ => h4
  have e1 : (fun x : Fin n → 𝒳 => mleScoreSample (mleExpDensity h T A) x η) =
      ∑ i, fun x : Fin n → 𝒳 => mleScore (mleExpDensity h T A) η (x i) := by
    funext x
    rw [mleScoreSample, Finset.sum_apply]
  rw [h2, mleFisherSample, e1]
  refine Eq.symm (e.trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, variance_congr h3,
    variance_sub_const hT.aestronglyMeasurable]

end ExpFamily

/-! ### Consistency -/

section Consistency

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω}

/-- The inequality of Gibbs for two densities with different laws. -/
theorem mle_gibbs_strict {f g : 𝒳 → ℝ} (hf : MleDensity ν f) (hg : MleDensity ν g)
    (hne : mleLaw ν f ≠ mleLaw ν g) (hpos : ∀ᵐ x ∂mleLaw ν f, 0 < g x)
    (hif : Integrable (fun x => Real.log (f x)) (mleLaw ν f))
    (hig : Integrable (fun x => Real.log (g x)) (mleLaw ν f)) :
    0 < ∫ x, (Real.log (f x) - Real.log (g x)) ∂mleLaw ν f := by
  have := hf.isProb
  have := hg.isProb
  have hu : ∀ x, 0 ≤ f x * (g x / f x) ∧ f x * (g x / f x) ≤ g x := by
    intro x
    by_cases h0 : f x = 0
    · rw [h0, zero_mul]
      exact ⟨le_rfl, hg.nonneg x⟩
    · rw [mul_div_cancel₀ _ h0]
      exact ⟨hg.nonneg x, le_rfl⟩
  have hiu : Integrable (fun x => f x * (g x / f x)) ν :=
    hg.integrable.mono' (hf.meas.mul (hg.meas.div hf.meas)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (hu x).1]
        exact (hu x).2)
  have hiu' : Integrable (fun x => g x / f x) (mleLaw ν f) :=
    (mle_integrable_iff hf.meas hf.nonneg _).2 hiu
  have hE : ∫ x, g x / f x ∂mleLaw ν f ≤ 1 := by
    rw [mle_integral hf.meas hf.nonneg, ← hg.integral_eq_one]
    exact integral_mono hiu hg.integrable fun x => (hu x).2
  by_contra hle
  rw [not_lt] at hle
  have hW : 0 ≤ᵐ[mleLaw ν f] fun x => (g x / f x - 1) + (Real.log (f x) - Real.log (g x)) := by
    filter_upwards [hpos, mle_law_pos (ν := ν) hf.meas] with x h1 h2
    have h3 := Real.log_le_sub_one_of_pos (div_pos h1 h2)
    rw [Real.log_div h1.ne' h2.ne'] at h3
    simp only [Pi.zero_apply]
    linarith
  have hi1 : Integrable (fun x => g x / f x - 1) (mleLaw ν f) := hiu'.sub (integrable_const _)
  have hi2 : Integrable (fun x => Real.log (f x) - Real.log (g x)) (mleLaw ν f) := hif.sub hig
  have hWi : Integrable (fun x => (g x / f x - 1) + (Real.log (f x) - Real.log (g x)))
      (mleLaw ν f) := hi1.add hi2
  have hW0 : ∫ x, ((g x / f x - 1) + (Real.log (f x) - Real.log (g x))) ∂mleLaw ν f = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hW)
    rw [integral_add hi1 hi2, integral_sub hiu' (integrable_const _), integral_const,
      probReal_univ, one_smul]
    linarith
  have h4 := (integral_eq_zero_iff_of_nonneg_ae hW hWi).1 hW0
  have h5 : ∀ᵐ x ∂mleLaw ν f, g x = f x := by
    filter_upwards [h4, hpos, mle_law_pos (ν := ν) hf.meas] with x h1 h2 h3
    by_contra h6
    have h7 := Real.log_lt_sub_one_of_pos (div_pos h2 h3) fun h8 =>
      h6 ((div_eq_one_iff_eq h3.ne').1 h8)
    rw [Real.log_div h2.ne' h3.ne'] at h7
    simp only [Pi.zero_apply] at h1
    linarith
  rw [mleLaw, ae_withDensity_iff hf.meas.ennreal_ofReal] at h5
  refine hne (Measure.eq_of_le_of_isProbabilityMeasure (withDensity_mono ?_))
  filter_upwards [h5] with x hx
  by_cases h0 : ENNReal.ofReal (f x) = 0
  · rw [h0]
    exact zero_le
  · rw [hx h0]

/-- With probability 1, the likelihood of the true density is larger than the likelihood of
another density for all large samples. -/
theorem mle_lik_lt {f g : 𝒳 → ℝ} (hf : MleDensity ν f) (hg : MleDensity ν g)
    (hne : mleLaw ν f ≠ mleLaw ν g) (hpos : ∀ᵐ x ∂mleLaw ν f, 0 < g x)
    (hif : Integrable (fun x => Real.log (f x)) (mleLaw ν f))
    (hig : Integrable (fun x => Real.log (g x)) (mleLaw ν f)) {X : ℕ → Ω → 𝒳}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = mleLaw ν f) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∏ i : Fin n, g (X i ω) < ∏ i : Fin n, f (X i ω) := by
  have hφ : Measurable fun x => Real.log (f x) - Real.log (g x) :=
    hf.meas.log.sub hg.meas.log
  have h1 := strong_law_ae_real (μ := μ)
    (fun i ω => Real.log (f (X i ω)) - Real.log (g (X i ω)))
    ((integrable_map_measure (μ := μ) (f := X 0) hφ.aestronglyMeasurable
      (hX 0).aemeasurable).1 (by rw [hlaw]; exact hif.sub hig))
    (fun i j hij => (hind.indepFun hij).comp hφ hφ)
    (fun i => IdentDistrib.comp (f := X i) (g := X 0)
      ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [hlaw, hlaw]⟩ hφ)
  have h2 : 0 < ∫ ω, (Real.log (f (X 0 ω)) - Real.log (g (X 0 ω))) ∂μ := by
    have h3 := integral_map (μ := μ) (φ := X 0) (hX 0).aemeasurable hφ.aestronglyMeasurable
    rw [hlaw] at h3
    rw [← h3]
    exact mle_gibbs_strict hf hg hne hpos hif hig
  have h4 : ∀ᵐ ω ∂μ, ∀ i, 0 < f (X i ω) ∧ 0 < g (X i ω) := by
    rw [ae_all_iff]
    intro i
    refine ae_of_ae_map (hX i).aemeasurable (p := fun y => 0 < f y ∧ 0 < g y) ?_
    rw [hlaw]
    exact (mle_law_pos hf.meas).and hpos
  filter_upwards [h1, h4] with ω h5 h6
  filter_upwards [h5.eventually (lt_mem_nhds h2)] with n h7
  have h8 : 0 < ∑ i ∈ range n, (Real.log (f (X i ω)) - Real.log (g (X i ω))) := by
    by_contra h9
    exact absurd h7 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h9) n.cast_nonneg))
  rw [sum_range, sum_sub_distrib, sub_pos] at h8
  have h10 := mle_lik_exp (f := fun (_ : Unit) => f) (x := fun i : Fin n => X i ω) (θ := ())
    fun i => (h6 i).1
  have h11 := mle_lik_exp (f := fun (_ : Unit) => g) (x := fun i : Fin n => X i ω) (θ := ())
    fun i => (h6 i).2
  rw [mleLik] at h10 h11
  rw [h10, h11, Real.exp_lt_exp]
  exact h8

/-- Let `Θ = {θ_0, θ_1, ..., θ_k}` be finite, let the model be identifiable, and let
`E_{θ_0} |ln f(X; θ_j)| < ∞` for each `j`. Then, with probability 1 under `P_{θ_0}`, the MLE is
unique and equal to `θ_0` for all large `n`.

In Lean: the condition `E_{θ_0} |ln f(X; θ_j)| < ∞` contains `f(X; θ_j) > 0` with probability
1, which is the hypothesis `hpos`, because the logarithm of 0 is 0 in Lean. -/
@[book "prop:mle-consistency-finite"]
theorem mle_consistency_finite {Θ : Type*} [Finite Θ] {f : Θ → 𝒳 → ℝ}
    (hf : ∀ θ, MleDensity ν (f θ)) (hid : PestIdentifiable fun θ => mleLaw ν (f θ)) (θ₀ : Θ)
    (hpos : ∀ θ, ∀ᵐ x ∂mleLaw ν (f θ₀), 0 < f θ x)
    (hint : ∀ θ, Integrable (fun x => Real.log (f θ x)) (mleLaw ν (f θ₀))) {X : ℕ → Ω → 𝒳}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = mleLaw ν (f θ₀)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ θ,
      IsMleEstimate (mleLik f fun i : Fin n => X i ω) θ ↔ θ = θ₀ := by
  have h1 : ∀ᵐ ω ∂μ, ∀ θ, θ ≠ θ₀ → ∀ᶠ n : ℕ in atTop,
      mleLik f (fun i : Fin n => X i ω) θ < mleLik f (fun i : Fin n => X i ω) θ₀ := by
    have := Finite.to_countable (α := Θ)
    rw [ae_all_iff]
    intro θ
    by_cases h : θ = θ₀
    · exact ae_of_all _ fun ω h2 => absurd h h2
    · filter_upwards [mle_lik_lt (hf θ₀) (hf θ) (fun h2 => h (hid h2).symm) (hpos θ)
        (hint θ₀) (hint θ) hX hind hlaw] with ω h2 _ using h2
  filter_upwards [h1] with ω h2
  have h3 : ∀ᶠ n : ℕ in atTop, ∀ θ, θ ≠ θ₀ →
      mleLik f (fun i : Fin n => X i ω) θ < mleLik f (fun i : Fin n => X i ω) θ₀ := by
    rw [eventually_all]
    intro θ
    by_cases h : θ = θ₀
    · exact Eventually.of_forall fun n h4 => absurd h h4
    · filter_upwards [h2 θ h] with n h4 _ using h4
  filter_upwards [h3] with n h4 θ
  constructor
  · intro h5
    by_contra h6
    exact absurd (h5 θ₀) (not_le.2 (h4 θ h6))
  · rintro rfl η
    by_cases h6 : η = θ
    · rw [h6]
    · exact (h4 η h6).le

/-- A concave function on an open interval that is smaller at `a < c` and at `b > c` than at
`c` has its maximum, and all its maximum points are in `(a, b)`. -/
theorem mle_concave_max {G : ℝ → ℝ} {Θ : Set ℝ} (hΘ : IsOpen Θ) (hG : ConcaveOn ℝ Θ G)
    {a b c : ℝ} (ha : a ∈ Θ) (hb : b ∈ Θ) (hac : a < c) (hcb : c < b) (h1 : G a < G c)
    (h2 : G b < G c) :
    (∃ θ ∈ Θ, IsMaxOn G Θ θ) ∧ ∀ θ ∈ Θ, IsMaxOn G Θ θ → a < θ ∧ θ < b := by
  have hsub : Set.Icc a b ⊆ Θ := hG.1.ordConnected.out ha hb
  have hc : c ∈ Θ := hsub ⟨hac.le, hcb.le⟩
  have h3 : ∀ θ ∈ Θ, θ ≤ a → G θ < G c := by
    intro θ hθ hle
    by_contra h4
    have h5 := hG.min_le_of_mem_Icc hθ hc (z := a) ⟨hle, hac.le⟩
    rw [min_eq_right (not_lt.1 h4)] at h5
    exact absurd h1 (not_lt.2 h5)
  have h4 : ∀ θ ∈ Θ, b ≤ θ → G θ < G c := by
    intro θ hθ hle
    by_contra h4
    have h5 := hG.min_le_of_mem_Icc hc hθ (z := b) ⟨hcb.le, hle⟩
    rw [min_eq_left (not_lt.1 h4)] at h5
    exact absurd h2 (not_lt.2 h5)
  constructor
  · obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨c, hac.le, hcb.le⟩
      ((hG.continuousOn hΘ).mono hsub)
    refine ⟨m, hsub hm, isMaxOn_iff.2 fun θ hθ => ?_⟩
    have h5 := isMaxOn_iff.1 hmax c ⟨hac.le, hcb.le⟩
    rcases le_or_gt θ a with h6 | h6
    · exact (h3 θ hθ h6).le.trans h5
    rcases le_or_gt b θ with h7 | h7
    · exact (h4 θ hθ h7).le.trans h5
    · exact isMaxOn_iff.1 hmax θ ⟨h6.le, h7.le⟩
  · intro θ hθ hmax
    have h5 := isMaxOn_iff.1 hmax c hc
    exact ⟨not_le.1 fun h6 => absurd (h3 θ hθ h6) (not_lt.2 h5),
      not_le.1 fun h6 => absurd (h4 θ hθ h6) (not_lt.2 h5)⟩

/-- Let `Θ` be an open interval, let the model be identifiable with `f(x; θ) > 0` for all `x`
and `θ`, and let `E_{θ_0} |ln f(X; θ)| < ∞` for every `θ ∈ Θ`. Assume that `θ ↦ ℓ_n(θ)` is
concave for every sample. Let `θ̂_n` be an MLE when one exists, and any point of `Θ` otherwise.
Then `θ̂_n → θ_0` in probability under `P_{θ_0}`, so the MLE is a consistent estimator.

In Lean: the estimators are measurable up to a null set. A concave function has a convex
domain, so the hypothesis `hconc` contains that `Θ` is an interval. -/
@[book "thm:mle-consistency"]
theorem mle_consistency [IsProbabilityMeasure μ] {Θ : Set ℝ} (hΘ : IsOpen Θ) {f : ℝ → 𝒳 → ℝ}
    (hf : ∀ θ ∈ Θ, MleDensity ν (f θ)) (hpos : ∀ θ ∈ Θ, ∀ x, 0 < f θ x)
    (hid : Set.InjOn (fun θ => mleLaw ν (f θ)) Θ) {θ₀ : ℝ} (h₀ : θ₀ ∈ Θ)
    (hint : ∀ θ ∈ Θ, Integrable (fun x => Real.log (f θ x)) (mleLaw ν (f θ₀)))
    (hconc : ∀ (n : ℕ) (x : Fin n → 𝒳), ConcaveOn ℝ Θ fun θ => ∑ i, Real.log (f θ (x i)))
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = mleLaw ν (f θ₀)) {t : ℕ → Ω → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (t n) μ)
    (ht : ∀ n ω, t n ω ∈ Θ ∧ ((∃ θ ∈ Θ, IsMaxOn (mleLik f fun i : Fin n => X i ω) Θ θ) →
      IsMaxOn (mleLik f fun i : Fin n => X i ω) Θ (t n ω))) :
    TendstoInMeasure μ t atTop fun _ => θ₀ := by
  refine tendstoInMeasure_of_tendsto_ae hm ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hΘ θ₀ h₀
  have hlt : ∀ θ ∈ Θ, θ ≠ θ₀ → ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      mleLik f (fun i : Fin n => X i ω) θ < mleLik f (fun i : Fin n => X i ω) θ₀ :=
    fun θ hθ h => mle_lik_lt (hf θ₀ h₀) (hf θ hθ) (fun h2 => h (hid h₀ hθ h2).symm)
      (ae_of_all _ (hpos θ hθ)) (hint θ₀ h₀) (hint θ hθ) hX hind hlaw
  have he : ∀ k : ℕ, 0 < min (δ / 2) (1 / ((k : ℝ) + 1)) ∧
      min (δ / 2) (1 / ((k : ℝ) + 1)) < δ := fun k =>
    ⟨lt_min (half_pos hδ) Nat.one_div_pos_of_nat, (min_le_left _ _).trans_lt (half_lt_self hδ)⟩
  have hmem : ∀ k : ℕ, θ₀ - min (δ / 2) (1 / ((k : ℝ) + 1)) ∈ Θ ∧
      θ₀ + min (δ / 2) (1 / ((k : ℝ) + 1)) ∈ Θ := by
    intro k
    constructor
    · refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (he k).1]
      exact (he k).2
    · refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (he k).1]
      exact (he k).2
  have key : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      |t n ω - θ₀| < min (δ / 2) (1 / ((k : ℝ) + 1)) := by
    rw [ae_all_iff]
    intro k
    have h1 := (he k).1
    filter_upwards [hlt _ (hmem k).1 (by linarith), hlt _ (hmem k).2 (by linarith)] with ω h2 h3
    filter_upwards [h2, h3] with n h4 h5
    have hl : ∀ θ ∈ Θ, mleLik f (fun i : Fin n => X i ω) θ =
        Real.exp (∑ i : Fin n, Real.log (f θ (X i ω))) := fun θ hθ =>
      mle_lik_exp fun i => hpos θ hθ _
    have hmax : ∀ θ ∈ Θ, IsMaxOn (mleLik f fun i : Fin n => X i ω) Θ θ ↔
        IsMaxOn (fun θ => ∑ i : Fin n, Real.log (f θ (X i ω))) Θ θ := by
      intro θ hθ
      rw [isMaxOn_iff, isMaxOn_iff]
      refine forall₂_congr fun η hη => ?_
      rw [hl η hη, hl θ hθ, Real.exp_le_exp]
    rw [hl _ (hmem k).1, hl _ h₀, Real.exp_lt_exp] at h4
    rw [hl _ (hmem k).2, hl _ h₀, Real.exp_lt_exp] at h5
    obtain ⟨⟨m, hmΘ, hmm⟩, h7⟩ := mle_concave_max hΘ (hconc n fun i => X i ω) (hmem k).1
      (hmem k).2 (by linarith) (by linarith) h4 h5
    have h8 := (ht n ω).2 ⟨m, hmΘ, (hmax m hmΘ).2 hmm⟩
    have h9 := h7 _ (ht n ω).1 ((hmax _ (ht n ω).1).1 h8)
    rw [abs_lt]
    constructor <;> linarith [h9.1, h9.2]
  filter_upwards [key] with ω h1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [h1 k] with n h2
  rw [Real.dist_eq]
  exact (h2.trans_le (min_le_right _ _)).trans hk

end Consistency

/-! ### The largest value of a normal likelihood -/

section NormalLik

variable {n : ℕ} {y m : Fin n → ℝ} {v : ℝ≥0} {s : ℝ}

/-- The likelihood of the data `y` for independent `Y_i` with the laws `N(m_i, v)`. -/
def mleNormLik (y m : Fin n → ℝ) (v : ℝ≥0) : ℝ := ∏ i, gaussianPDFReal (m i) v (y i)

/-- The number `exp(-(n/2)(ln(2π s/n) + 1))`, the largest value of a normal likelihood with the
residual sum of squares `s`. -/
def mleNormMax (n : ℕ) (s : ℝ) : ℝ :=
  Real.exp (-((n : ℝ) / 2) * (Real.log (2 * Real.pi * (s / n)) + 1))

theorem mle_norm_lik_eq (hv : v ≠ 0) :
    mleNormLik y m v = Real.exp (-((n : ℝ) / 2) * Real.log (2 * Real.pi * v) -
      (∑ i, (y i - m i) ^ 2) / (2 * v)) := by
  have hv' : (0 : ℝ) < v := by positivity
  have ha : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  have h1 : (√(2 * Real.pi * v))⁻¹ = Real.exp (-(Real.log (2 * Real.pi * v) / 2)) := by
    rw [← Real.log_sqrt ha.le, Real.exp_neg, Real.exp_log (Real.sqrt_pos.2 ha)]
  simp only [mleNormLik, gaussianPDFReal, h1, ← Real.exp_add]
  rw [← Real.exp_sum]
  congr 1
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div,
    sum_neg_distrib]
  ring

theorem mle_norm_lik_le (hn : 0 < n) (hs : 0 < s) (h : s ≤ ∑ i, (y i - m i) ^ 2)
    (hv : v ≠ 0) : mleNormLik y m v ≤ mleNormMax n s := by
  have hv' : (0 : ℝ) < v := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : 0 < s / n / v := by positivity
  have h1 := Real.log_le_sub_one_of_pos hu
  have h2 : Real.log (2 * Real.pi * (s / n)) =
      Real.log (2 * Real.pi * v) + Real.log (s / n / v) := by
    rw [← Real.log_mul (by positivity) hu.ne']
    congr 1
    field_simp
  have h3 : (n : ℝ) / 2 * (s / n / v) = s / (2 * v) := by field_simp
  have h4 : s / (2 * v) ≤ (∑ i, (y i - m i) ^ 2) / (2 * v) := by gcongr
  rw [mle_norm_lik_eq hv, mleNormMax, h2, Real.exp_le_exp]
  have h5 : (n : ℝ) / 2 * Real.log (s / n / v) ≤ (n : ℝ) / 2 * (s / n / v - 1) := by gcongr
  linarith

theorem mle_norm_lik_eq_max (hn : 0 < n) (hs : 0 < s) (h : ∑ i, (y i - m i) ^ 2 = s) :
    mleNormLik y m (s / n).toNNReal = mleNormMax n s := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 0 < s / n := by positivity
  rw [mle_norm_lik_eq (Real.toNNReal_pos.2 h1).ne', h, Real.coe_toNNReal _ h1.le, mleNormMax]
  congr 1
  field_simp
  ring

/-- The supremum of a normal likelihood over a set of parameters `θ` with the means `μ θ` and
the variances `w θ`, when the smallest sum of squares `s > 0` is taken together with the
variance `s/n`. -/
theorem mle_norm_sup {Θ : Type*} (hn : 0 < n) (hs : 0 < s) (μ : Θ → Fin n → ℝ) (w : Θ → ℝ≥0)
    (hw : ∀ θ, w θ ≠ 0) (hle : ∀ θ, s ≤ ∑ i, (y i - μ θ i) ^ 2) {θ₀ : Θ}
    (h0 : ∑ i, (y i - μ θ₀ i) ^ 2 = s) (hw0 : w θ₀ = (s / n).toNNReal) :
    ⨆ θ, mleNormLik y (μ θ) (w θ) = mleNormMax n s := by
  have : Nonempty Θ := ⟨θ₀⟩
  have h1 : ∀ θ, mleNormLik y (μ θ) (w θ) ≤ mleNormMax n s := fun θ =>
    mle_norm_lik_le hn hs (hle θ) (hw θ)
  refine le_antisymm (ciSup_le h1) ?_
  rw [← mle_norm_lik_eq_max (m := μ θ₀) hn hs h0, ← hw0]
  exact le_ciSup (f := fun θ => mleNormLik y (μ θ) (w θ))
    ⟨mleNormMax n s, Set.forall_mem_range.2 h1⟩ θ₀

theorem mle_norm_ratio (hn : 0 < n) {s₀ : ℝ} (hs : 0 < s) (hs0 : 0 < s₀) :
    mleNormMax n s₀ / mleNormMax n s = (s / s₀) ^ ((n : ℝ) / 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ r : ℝ, 0 < r → Real.log (2 * Real.pi * (r / n)) =
      Real.log (2 * Real.pi / n) + Real.log r := fun r hr => by
    rw [← Real.log_mul (by positivity) hr.ne']
    congr 1
    ring
  rw [mleNormMax, mleNormMax, ← Real.exp_sub, Real.rpow_def_of_pos (div_pos hs hs0),
    Real.log_div hs.ne' hs0.ne', h1 s hs, h1 s₀ hs0]
  congr 1
  ring

end NormalLik

end

end Math3.P2
