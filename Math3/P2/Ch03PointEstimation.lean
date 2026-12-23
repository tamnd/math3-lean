/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.CondVar
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Math3.P2.Ch01DescriptiveStatistics
import Math3.P2.Ch02SamplingLaws

/-!
# P2 Chapter 3: point estimation

This module states and proves results of Chapter 3 of the volume P2.

* Statistical models, identifiable models, estimators, the bias and the mean squared error,
  with the split of the mean squared error into the variance and the squared bias.
* Consistent estimators: a mean squared error that tends to 0 gives consistency, and
  continuous maps keep convergence in probability and almost sure convergence.
* The method of moments.
* Sufficient statistics and the factorization theorem for a finite sample space.
* Exponential families, the joint function of a sample, and complete statistics.
* The theorem of Rao and Blackwell: the conditional expectation keeps the bias and lowers the
  mean squared error by the mean conditional variance.
* The mean squared errors of the estimators of a normal variance.
* The consistency of the method of moments, and the theorem of Lehmann and Scheffé.

Not stated here: the estimators from the maximum, and the efficiency of the median against the
mean. The moments of an exponential family from the log-normalizer are in Chapter 4.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P2

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

/-! ### Models and estimators -/

/-- Let `X` be a random object with values in a set `𝒳`, the sample space. A **statistical
model** for `X` is a family `{P_θ : θ ∈ Θ}` of laws on `𝒳`. The index `θ` is the parameter,
and the set `Θ` is the parameter space. The model is parametric when `Θ` is a subset of `ℝ^k`
for some `k`. We assume that `X` has the law `P_θ` for one value of `θ`, the true value, which
is not known.

In Lean: a model is a map from the parameter type `Θ` to measures on `𝒳`. -/
@[book "def:pest-model"]
abbrev PestModel (Θ 𝒳 : Type*) [MeasurableSpace 𝒳] : Type _ := Θ → Measure 𝒳

/-- A model `{P_θ : θ ∈ Θ}` is **identifiable** when the map `θ ↦ P_θ` is one to one: if
`θ ≠ θ'`, then `P_θ ≠ P_θ'`, so some event `B` has `P_θ(X ∈ B) ≠ P_θ'(X ∈ B)`. -/
@[book "def:pest-identifiable"]
def PestIdentifiable {Θ 𝒳 : Type*} [MeasurableSpace 𝒳] (P : PestModel Θ 𝒳) : Prop :=
  Function.Injective P

/-- Let `{P_θ : θ ∈ Θ}` be a model for the data `X`, and let `g(θ)` be the number we want to
know. An **estimator** of `g(θ)` is a statistic `T = t(X)` used to guess `g(θ)`. Here `t` is a
known function on the sample space, and it does not depend on `θ`. The value `t(x)` at the
observed data is the estimate.

In Lean: `pestEstimator t X` is the random variable `t ∘ X`. -/
@[book "def:pest-estimator"]
def pestEstimator {Ω 𝒳 : Type*} (t : 𝒳 → ℝ) (X : Ω → 𝒳) : Ω → ℝ := t ∘ X

section Risk

variable {Θ 𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Let `T` be an estimator of `g(θ)` with `E_θ |T| < ∞` for each `θ`. The **bias** of `T` is
the function `b_T(θ) = E_θ T - g(θ)`, `θ ∈ Θ`. The estimator is **unbiased** when `b_T(θ) = 0`
for every `θ ∈ Θ`.

In Lean: the estimator is a function `t` on the sample space, and `E_θ` is the integral for
`P θ`. -/
@[book "def:pest-bias"]
def pestBias (P : PestModel Θ 𝒳) (t : 𝒳 → ℝ) (g : Θ → ℝ) (θ : Θ) : ℝ :=
  ∫ x, t x ∂P θ - g θ

/-- The estimator `t` is **unbiased** for `g` when its bias is `0` at every `θ`. -/
@[book "def:pest-bias"]
def PestUnbiased (P : PestModel Θ 𝒳) (t : 𝒳 → ℝ) (g : Θ → ℝ) : Prop :=
  ∀ θ, pestBias P t g θ = 0

/-- The **mean squared error** of an estimator `T` of `g(θ)` is the function
`MSE_T(θ) = E_θ (T - g(θ))²`, `θ ∈ Θ`. -/
@[book "def:pest-mse"]
def pestMse (P : PestModel Θ 𝒳) (t : 𝒳 → ℝ) (g : Θ → ℝ) (θ : Θ) : ℝ :=
  ∫ x, (t x - g θ) ^ 2 ∂P θ

/-- If `E_θ T² < ∞`, then `MSE_T(θ) = Var_θ T + b_T(θ)²`. -/
@[book "thm:pest-bias-variance"]
theorem pest_bias_variance (P : PestModel Θ 𝒳) (t : 𝒳 → ℝ) (g : Θ → ℝ) (θ : Θ)
    [IsProbabilityMeasure (P θ)] (ht : MemLp t 2 (P θ)) :
    pestMse P t g θ = variance t (P θ) + pestBias P t g θ ^ 2 := by
  have h := variance_eq_sub ht
  have e : ∫ x, t x ^ 2 ∂P θ = ∫ x, (t ^ 2) x ∂P θ := rfl
  have hc : ∫ _x, g θ ^ 2 ∂P θ = g θ ^ 2 := by simp
  have hexp : (fun x => (t x - g θ) ^ 2) = fun x => t x ^ 2 - 2 * g θ * t x + g θ ^ 2 := by
    funext x
    ring
  have hi : Integrable (fun x => t x ^ 2 - 2 * g θ * t x) (P θ) :=
    ht.integrable_sq.sub ((ht.integrable one_le_two).const_mul _)
  unfold pestMse pestBias
  rw [hexp, integral_add hi (integrable_const _),
    integral_sub ht.integrable_sq ((ht.integrable one_le_two).const_mul _), integral_const_mul, hc]
  linear_combination e - h

/-! ### Consistency -/

/-- A sequence of estimators `T_n` of `g(θ)` is a **consistent estimator** of `g(θ)`, or
consistent, when, for every `θ ∈ Θ` and every `ε > 0`,
`lim_{n → ∞} P_θ(|T_n - g(θ)| > ε) = 0`. It is **strongly consistent** when `T_n → g(θ)`
almost surely under `P_θ`, for every `θ`.

In Lean: convergence in measure of Mathlib, which uses the events `|T_n - g(θ)| ≥ ε`; this
gives the same notion. -/
@[book "def:pest-consistent"]
def PestConsistent (P : PestModel Θ 𝒳) (T : ℕ → 𝒳 → ℝ) (g : Θ → ℝ) : Prop :=
  ∀ θ, TendstoInMeasure (P θ) T atTop fun _ => g θ

/-- The estimators `T_n` are **strongly consistent** for `g(θ)` when `T_n → g(θ)` almost surely
under `P_θ`, for every `θ`. -/
@[book "def:pest-consistent"]
def PestStronglyConsistent (P : PestModel Θ 𝒳) (T : ℕ → 𝒳 → ℝ) (g : Θ → ℝ) : Prop :=
  ∀ θ, ∀ᵐ x ∂P θ, Tendsto (fun n => T n x) atTop (𝓝 (g θ))

/-- If `MSE_{T_n}(θ) → 0` as `n → ∞` for every `θ ∈ Θ`, then `T_n` is consistent for `g(θ)`.
The condition holds exactly when the bias and the variance of `T_n` both tend to 0, for every
`θ`.

In Lean: the first sentence, for `(T_n - g(θ))²` integrable.

Partial: That the condition holds exactly when the bias and the variance of `T_n` both tend to `0`
is left out. -/
@[book "prop:pest-mse-consistent"]
theorem pest_mse_consistent (P : PestModel Θ 𝒳) [∀ θ, IsProbabilityMeasure (P θ)]
    (T : ℕ → 𝒳 → ℝ) (g : Θ → ℝ)
    (hint : ∀ θ n, Integrable (fun x => (T n x - g θ) ^ 2) (P θ))
    (h : ∀ θ, Tendsto (fun n => pestMse P (T n) g θ) atTop (𝓝 0)) :
    PestConsistent P T g := by
  intro θ
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := by positivity
  have hlim := (h θ).div_const (ε ^ 2)
  rw [zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => measureReal_nonneg) fun n => ?_
  have hsub : {x | ε ≤ dist (T n x) (g θ)} ⊆ {x | ε ^ 2 ≤ (T n x - g θ) ^ 2} := by
    intro x hx
    have hx' : ε ≤ |T n x - g θ| := by
      rw [← Real.dist_eq]
      exact hx
    have := pow_le_pow_left₀ hε.le hx' 2
    rwa [sq_abs] at this
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => sq_nonneg (T n x - g θ))
    (hint θ n) (ε ^ 2)
  rw [le_div_iff₀ hε2]
  unfold pestMse
  calc (P θ).real {x | ε ≤ dist (T n x) (g θ)} * ε ^ 2
      ≤ (P θ).real {x | ε ^ 2 ≤ (T n x - g θ) ^ 2} * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (measureReal_mono hsub) hε2.le
    _ ≤ ∫ x, (T n x - g θ) ^ 2 ∂P θ := by
        rw [mul_comm]
        exact hm

end Risk

section ContinuousMap

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U V : ℕ → Ω → ℝ} {a b : ℝ}
  {h : ℝ × ℝ → ℝ}

/-- Let `U_n` and `V_n` be random variables with `U_n → a` and `V_n → b` in probability, for
numbers `a` and `b`. If `h` is a function on `ℝ²` that is continuous at `(a, b)`, then
`h(U_n, V_n) → h(a, b)` in probability. The same holds for almost sure convergence, and for any
finite number of sequences.

In Lean: the first sentence. The theorem `pest_continuous_map_ae` gives almost sure convergence.

Partial: The case of more than two sequences is left out. -/
@[book "lem:pest-continuous-map"]
theorem pest_continuous_map (hh : ContinuousAt h (a, b))
    (hU : TendstoInMeasure μ U atTop fun _ => a) (hV : TendstoInMeasure μ V atTop fun _ => b) :
    TendstoInMeasure μ (fun n ω => h (U n ω, V n ω)) atTop fun _ => h (a, b) := by
  rw [tendstoInMeasure_iff_dist] at hU hV ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hh ε hε
  have hsub : ∀ n, {ω | ε ≤ dist (h (U n ω, V n ω)) (h (a, b))} ⊆
      {ω | δ ≤ dist (U n ω) a} ∪ {ω | δ ≤ dist (V n ω) b} := by
    intro n ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hc
    have hd : dist (U n ω, V n ω) (a, b) < δ := by
      rw [Prod.dist_eq]
      exact max_lt hc.1 hc.2
    exact absurd (hball hd) (not_lt.2 hω)
  have hlim := (hU δ hδ).add (hV δ hδ)
  rw [add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => (measure_mono (hsub n)).trans (measure_union_le _ _)

/-- Almost sure form of `pest_continuous_map`: if `U_n → a` and `V_n → b` almost surely and
`h` is continuous at `(a, b)`, then `h(U_n, V_n) → h(a, b)` almost surely. -/
@[book "lem:pest-continuous-map"]
theorem pest_continuous_map_ae (hh : ContinuousAt h (a, b))
    (hU : ∀ᵐ ω ∂μ, Tendsto (fun n => U n ω) atTop (𝓝 a))
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => V n ω) atTop (𝓝 b)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => h (U n ω, V n ω)) atTop (𝓝 (h (a, b))) := by
  filter_upwards [hU, hV] with ω h1 h2
  exact hh.tendsto.comp (h1.prodMk_nhds h2)

end ContinuousMap

/-! ### The method of moments -/

/-- The sample moment `m̂_j = (1/n) ∑ x_i^j`. -/
def pestSampleMoment {n : ℕ} (x : Fin n → ℝ) (j : ℕ) : ℝ := descMean fun i => x i ^ j

open Classical in
/-- Suppose that the moment map `μ` is one to one on `Θ`, with the image `U ⊆ ℝ^k`. When the
vector `m̂ = (m̂_1, ..., m̂_k)` lies in `U`, the **method of moments** estimator is the unique
`θ̂ ∈ Θ` with `μ(θ̂) = m̂`, that is `θ̂ = μ⁻¹(m̂)`. When `m̂` lies outside `U`, the estimator
takes some fixed value in `Θ`.

In Lean: `θ₀` is the fixed value, and the moments are indexed from `0`, so the component `j`
is the moment of order `j + 1`. -/
@[book "def:pest-method-of-moments"]
def pestMoM {Θ : Type*} {k n : ℕ} (μ : Θ → Fin k → ℝ) (θ₀ : Θ)
    (x : Fin n → ℝ) : Θ :=
  if h : ∃ θ, μ θ = fun j : Fin k => pestSampleMoment x ((j : ℕ) + 1) then h.choose else θ₀

/-! ### Sufficiency -/

section Sufficiency

variable {Θ 𝒳 S : Type*}

/-- Let `{P_θ : θ ∈ Θ}` be a model for the data `X`. A statistic `T = t(X)` is **sufficient**
for `θ` when the conditional law of `X` given `T` is the same for all `θ`. For a discrete model
this means that `P_θ(X = x | T = s)` does not depend on `θ`, for all `x` and all `s` with
`P_θ(T = s) > 0`. In general it means that for each event `B` there is one function `q_B` with
`P_θ(X ∈ B | T) = q_B(T)` for every `θ`.

In Lean: the general form, with the conditional expectation of the indicator of `B` given the
σ-algebra of `t`. The form `PestSufficientMass` is the discrete one. -/
@[book "def:pest-sufficient"]
def PestSufficient [MeasurableSpace 𝒳] [MeasurableSpace S] (P : PestModel Θ 𝒳) (t : 𝒳 → S) :
    Prop :=
  ∀ B : Set 𝒳, MeasurableSet B → ∃ q : S → ℝ, Measurable q ∧
    ∀ θ, (P θ)[B.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap t ‹_›] =ᵐ[P θ] q ∘ t

variable [Fintype 𝒳] [DecidableEq S]

/-- The conditional probability `P_θ(X = x | T = t(x))` for the mass functions `f(·; θ)` on a
finite sample space. -/
def pestCondProb (f : Θ → 𝒳 → ℝ) (t : 𝒳 → S) (θ : Θ) (x : 𝒳) : ℝ :=
  f θ x / ∑ y ∈ univ.filter (fun y => t y = t x), f θ y

/-- The discrete form of `def:pest-sufficient`, for the mass functions `f(·; θ)` on a finite
sample space: `P_θ(X = x | T = t(x))` does not depend on `θ` when `P_θ(T = t(x)) > 0`. For
`s ≠ t(x)` the conditional probability is `0` for each `θ`. -/
@[book "def:pest-sufficient"]
def PestSufficientMass (f : Θ → 𝒳 → ℝ) (t : 𝒳 → S) : Prop :=
  ∃ q : 𝒳 → ℝ, ∀ θ x, 0 < ∑ y ∈ univ.filter (fun y => t y = t x), f θ y →
    pestCondProb f t θ x = q x

/-- Let the model have the mass functions `f(x; θ)` on a countable sample space. A statistic
`T = t(X)` is sufficient for `θ` if and only if there are functions `g` and `h` with
`f(x; θ) = g(t(x); θ) h(x)` for all `x` and all `θ`. The same holds for a model with densities
`f(x; θ)` on `ℝ^n`, with the condition for almost all `x`.

In Lean: the first sentence, for a finite sample space and nonnegative mass functions, with
sufficiency in the form `PestSufficientMass`.

Partial: The case of a countable sample space that is not finite, and the case of densities on `ℝⁿ`,
are left out. -/
@[book "thm:pest-factorization"]
theorem pest_factorization (f : Θ → 𝒳 → ℝ) (t : 𝒳 → S) (hf : ∀ θ x, 0 ≤ f θ x) :
    PestSufficientMass f t ↔
      ∃ (g : S → Θ → ℝ) (h : 𝒳 → ℝ), ∀ x θ, f θ x = g (t x) θ * h x := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨fun s θ => ∑ y ∈ univ.filter (fun y => t y = s), f θ y, q, fun x θ => ?_⟩
    dsimp only
    rcases (sum_nonneg fun y _ => hf θ y :
      0 ≤ ∑ y ∈ univ.filter (fun y => t y = t x), f θ y).lt_or_eq with hZ | hZ
    · have hqx := hq θ x hZ
      unfold pestCondProb at hqx
      rw [← hqx]
      have hZ0 := hZ.ne'
      field_simp
    · have hx : f θ x ≤ ∑ y ∈ univ.filter (fun y => t y = t x), f θ y :=
        single_le_sum (fun y _ => hf θ y) (mem_filter.2 ⟨mem_univ x, rfl⟩)
      rw [← hZ, zero_mul]
      linarith [hf θ x]
  · rintro ⟨g, h, hfac⟩
    refine ⟨fun x => h x / ∑ y ∈ univ.filter (fun y => t y = t x), h y, fun θ x hZ => ?_⟩
    have hZ' : ∑ y ∈ univ.filter (fun y => t y = t x), f θ y =
        g (t x) θ * ∑ y ∈ univ.filter (fun y => t y = t x), h y := by
      rw [mul_sum]
      refine sum_congr rfl fun y hy => ?_
      rw [hfac, (mem_filter.1 hy).2]
    have hg : g (t x) θ ≠ 0 := by
      intro h0
      rw [hZ', h0, zero_mul] at hZ
      exact lt_irrefl _ hZ
    unfold pestCondProb
    rw [hZ', hfac]
    exact mul_div_mul_left _ _ hg

end Sufficiency

/-! ### Exponential families and complete statistics -/

/-- A model `{P_θ : θ ∈ Θ}` with mass or density functions `f(x; θ)` is a `k`-parameter
**exponential family** when `f(x; θ) = h(x) exp(∑_{j=1}^k η_j(θ) T_j(x) - B(θ))` for all `x`
and `θ`, for some functions `h ≥ 0`, `T_1, ..., T_k` of `x` and `η_1, ..., η_k`, `B` of `θ`.
When we use `η = (η_1, ..., η_k)` itself as the parameter, the family is in its natural form
`f(x; η) = h(x) exp(η · T(x) - A(η))`, `A(η) = ln ∫ h(x) e^{η · T(x)} dx`, with a sum in place
of the integral for mass functions. Then `η` is the **natural parameter**, and `A` is the
**log-normalizer**. The natural parameter space is the set of `η` with `A(η) < ∞`.

In Lean: `PestExpFamily k f` is the first sentence. The log-normalizer is
`pestLogNormalizer`, for densities on `ℝ`.

Partial: The natural parameter space, and the log-normalizer with a sum for mass functions, are left
out. -/
@[book "def:pest-exponential-family"]
def PestExpFamily {Θ 𝒳 : Type*} (k : ℕ) (f : Θ → 𝒳 → ℝ) : Prop :=
  ∃ (h : 𝒳 → ℝ) (T : Fin k → 𝒳 → ℝ) (η : Fin k → Θ → ℝ) (B : Θ → ℝ),
    (∀ x, 0 ≤ h x) ∧ ∀ x θ, f θ x = h x * Real.exp (∑ j, η j θ * T j x - B θ)

/-- The **log-normalizer** `A(η) = ln ∫ h(x) e^{η · T(x)} dx` of a family of densities on `ℝ` in
natural form. -/
@[book "def:pest-exponential-family"]
def pestLogNormalizer {k : ℕ} (h : ℝ → ℝ) (T : Fin k → ℝ → ℝ) (η : Fin k → ℝ) :
    ℝ :=
  Real.log (∫ x, h x * Real.exp (∑ j, η j * T j x))

/-- Let `X_1, ..., X_n` be a sample from a `k`-parameter exponential family. Then the sample
has the joint function
`∏ f(x_i; θ) = (∏ h(x_i)) exp(∑_j η_j(θ) ∑_i T_j(x_i) - n B(θ))`, and the vector of sums
`(∑_i T_1(X_i), ..., ∑_i T_k(X_i))` is sufficient for `θ`.

In Lean: the joint function.

Partial: That the vector of sums `(∑_i T_1(X_i), ..., ∑_i T_k(X_i))` is sufficient for `θ` is left
out. -/
theorem pest_expfam_joint {Θ 𝒳 : Type*} {k n : ℕ} (h : 𝒳 → ℝ) (T : Fin k → 𝒳 → ℝ)
    (η : Fin k → Θ → ℝ) (B : Θ → ℝ) (x : Fin n → 𝒳) (θ : Θ) :
    ∏ i, (h (x i) * Real.exp (∑ j, η j θ * T j (x i) - B θ)) =
      (∏ i, h (x i)) * Real.exp (∑ j, η j θ * ∑ i, T j (x i) - n * B θ) := by
  have e : ∑ i, (∑ j, η j θ * T j (x i) - B θ) = ∑ j, η j θ * ∑ i, T j (x i) - n * B θ := by
    rw [sum_sub_distrib, sum_comm]
    simp only [mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [prod_mul_distrib, ← Real.exp_sum, e]

/-- A statistic `T` is complete for the model, or a **complete statistic**, when, for every
function `φ` with `E_θ |φ(T)| < ∞` for all `θ`, `E_θ φ(T) = 0` for all `θ ∈ Θ` implies
`P_θ(φ(T) = 0) = 1` for all `θ ∈ Θ`. -/
@[book "def:pest-complete"]
def PestComplete {Θ 𝒳 S : Type*} [MeasurableSpace 𝒳] (P : PestModel Θ 𝒳) (t : 𝒳 → S) :
    Prop :=
  ∀ φ : S → ℝ, (∀ θ, Integrable (fun x => φ (t x)) (P θ)) →
    (∀ θ, ∫ x, φ (t x) ∂P θ = 0) → ∀ θ, ∀ᵐ x ∂P θ, φ (t x) = 0

/-! ### The theorem of Rao and Blackwell -/

/-- Let `T` be a sufficient statistic, let `δ` be an estimator of `g(θ)` with `E_θ δ² < ∞` for
all `θ`, and let `δ* = E(δ | T)`. Then for every `θ`:

1. `E_θ δ* = E_θ δ`, so `δ*` has the same bias as `δ`;
2. `MSE_{δ*}(θ) = MSE_δ(θ) - E_θ Var_θ(δ | T) ≤ MSE_δ(θ)`;
3. equality holds in 2 only if `δ = δ*` with probability 1 under `P_θ`.

In Lean: parts 1 and 2, for one `θ`, with `δ*` the conditional expectation of `δ` under `P θ` given
a sub-σ-algebra `m`, such as the σ-algebra of `T`. Sufficiency makes `δ*` the same for all `θ`; the
equations hold for each `θ` without it.

Partial: Part 3, that equality holds in part 2 only if `δ = δ*` with probability `1`, is left
out. -/
@[book "thm:pest-rao-blackwell"]
theorem pest_rao_blackwell {Θ 𝒳 : Type*} {m : MeasurableSpace 𝒳} [m₀ : MeasurableSpace 𝒳]
    (P : PestModel Θ 𝒳) (g : Θ → ℝ) (θ : Θ) [IsProbabilityMeasure (P θ)] (hm : m ≤ m₀)
    {δ : 𝒳 → ℝ} (hδ : MemLp δ 2 (P θ)) :
    pestBias P ((P θ)[δ | m]) g θ = pestBias P δ g θ ∧
      pestMse P ((P θ)[δ | m]) g θ = pestMse P δ g θ - ∫ x, condVar m δ (P θ) x ∂P θ ∧
      pestMse P ((P θ)[δ | m]) g θ ≤ pestMse P δ g θ := by
  have h1 : pestBias P ((P θ)[δ | m]) g θ = pestBias P δ g θ := by
    unfold pestBias
    rw [integral_condExp hm]
  have h2 : pestMse P ((P θ)[δ | m]) g θ = pestMse P δ g θ - ∫ x, condVar m δ (P θ) x ∂P θ := by
    rw [pest_bias_variance P _ g θ (hδ.condExp (m := m) one_le_two),
      pest_bias_variance P δ g θ hδ, h1, ← integral_condVar_add_variance_condExp hm hδ]
    ring
  refine ⟨h1, h2, ?_⟩
  rw [h2]
  have : 0 ≤ ∫ x, condVar m δ (P θ) x ∂P θ := by
    refine integral_nonneg_of_ae ?_
    have hc := condExp_nonneg (μ := P θ) (m := m) (f := (δ - (P θ)[δ | m]) ^ 2)
      (ae_of_all _ fun x => sq_nonneg ((δ - (P θ)[δ | m]) x))
    filter_upwards [hc] with x hx
    exact hx
  linarith

section

open scoped NNReal

/-! ### The estimators of a normal variance -/

section NormalVariance

theorem pest_chiSq_mse (k : ℕ) {s d : ℝ} (hd : 0 < d) :
    ∫ y, (s / d * y - s) ^ 2 ∂(sdistChiSq k) = (2 * k + (k - d) ^ 2) / d ^ 2 * s ^ 2 := by
  have : IsProbabilityMeasure (sdistChiSq k) := by
    unfold sdistChiSq
    infer_instance
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (sdistChiSq k)) := by
    refine interior_mono (s := Set.Iio (1 / 2)) (fun t ht => sdist_chiSq_integrable_exp k ht) ?_
    rw [interior_Iio]
    exact (by norm_num : (0 : ℝ) < 1 / 2)
  have hL : MemLp (fun y : ℝ => y) 2 (sdistChiSq k) :=
    memLp_of_mem_interior_integrableExpSet h0 2
  have h1 := pest_bias_variance (fun _ : Unit => sdistChiSq k) (fun y => s / d * y)
    (fun _ => s) () (hL.const_mul _)
  have h2 := (sdist_chi_squared_mgf k).2
  have h3 : variance (fun y : ℝ => y) (sdistChiSq k) = 2 * k := h2.2
  rw [variance_const_mul, h3] at h1
  unfold pestMse pestBias at h1
  rw [integral_const_mul, h2.1] at h1
  rw [h1]
  have := hd.ne'
  field_simp

/-- Let `X_1, ..., X_n` be a normal sample with `n ≥ 2`, and for `d > 0` let `V_d = W / d`,
where `W = ∑ (X_i - X̄_n)²`. Then
`MSE_{V_d}(σ²) = (2(n - 1) + (n - 1 - d)²) / d² · σ⁴`. In particular `S_n² = V_{n-1}` has the
mean squared error `2σ⁴/(n - 1)`, and `σ̂_n² = V_n` has `(2n - 1)/n² · σ⁴`, which is smaller.
Among all `V_d`, the smallest mean squared error is `2σ⁴/(n + 1)`, at `d = n + 1`.

In Lean: the model is `θ = (μ, σ) ↦ N(μ, σ²)^n`, and `σ > 0`. The last part says that the mean
squared error at `d` is at least `2σ⁴/(n + 1)`, with equality only at `d = n + 1`. -/
@[book "prop:pest-s2-mse"]
theorem pest_s2_mse {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) {σ : NNReal} (hσ : σ ≠ 0) :
    let P : PestModel (ℝ × NNReal) (Fin n → ℝ) := fun θ =>
      Measure.pi fun _ => gaussianReal θ.1 (θ.2 ^ 2)
    let V : ℝ → (Fin n → ℝ) → ℝ := fun d x => (∑ i, (x i - descMean x) ^ 2) / d
    let g : ℝ × NNReal → ℝ := fun θ => (θ.2 : ℝ) ^ 2
    (∀ d : ℝ, 0 < d → pestMse P (V d) g (μ, σ) =
      (2 * (n - 1) + (n - 1 - d) ^ 2) / d ^ 2 * (σ : ℝ) ^ 4) ∧
    pestMse P descSampleVar g (μ, σ) = 2 * (σ : ℝ) ^ 4 / (n - 1) ∧
    pestMse P descHatVar g (μ, σ) = (2 * n - 1) / n ^ 2 * (σ : ℝ) ^ 4 ∧
    pestMse P descHatVar g (μ, σ) < pestMse P descSampleVar g (μ, σ) ∧
    ∀ d : ℝ, 0 < d → 2 * (σ : ℝ) ^ 4 / (n + 1) ≤ pestMse P (V d) g (μ, σ) ∧
      (pestMse P (V d) g (μ, σ) = 2 * (σ : ℝ) ^ 4 / (n + 1) ↔ d = n + 1) := by
  intro P V g
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hs0 : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hs4 : (0 : ℝ) < (σ : ℝ) ^ 4 := by positivity
  have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hmean : Continuous fun x : Fin n → ℝ => descMean x := by
    unfold descMean
    fun_prop
  have hSm : Continuous fun x : Fin n → ℝ => descSampleVar x := by
    unfold descSampleVar
    fun_prop
  have hlaw := (sdist_normal_sample hn hσ
    (sdist_pi_sample n (gaussianReal μ (σ ^ 2)))).2.1
  have hall : ∀ d : ℝ, 0 < d → pestMse P (V d) g (μ, σ) =
      (2 * (n - 1) + (n - 1 - d) ^ 2) / d ^ 2 * (σ : ℝ) ^ 4 := by
    intro d hd
    have h1 := pest_chiSq_mse (n - 1) (s := (σ : ℝ) ^ 2) hd
    rw [← hlaw, integral_map (by fun_prop)
      (Continuous.aestronglyMeasurable (by fun_prop)), hcast] at h1
    rw [← show ((σ : ℝ) ^ 2) ^ 2 = (σ : ℝ) ^ 4 by ring, ← h1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [V, g, descSampleVar]
    congr 1
    field_simp
  have hS : descSampleVar = V (n - 1) := rfl
  have hH : descHatVar = V n := rfl
  have hS' : pestMse P descSampleVar g (μ, σ) = 2 * (σ : ℝ) ^ 4 / (n - 1) := by
    rw [hS, hall _ hn1]
    field_simp
    ring
  have hH' : pestMse P descHatVar g (μ, σ) = (2 * n - 1) / n ^ 2 * (σ : ℝ) ^ 4 := by
    rw [hH, hall _ hn0]
    ring
  refine ⟨hall, hS', hH', ?_, fun d hd => ?_⟩
  · rw [hS', hH', div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) hn1]
    nlinarith [mul_pos hs4 hn0]
  · have h2 : pestMse P (V d) g (μ, σ) - 2 * (σ : ℝ) ^ 4 / (n + 1) =
        (n - 1) * (d - (n + 1)) ^ 2 / ((n + 1) * d ^ 2) * (σ : ℝ) ^ 4 := by
      rw [hall d hd]
      field_simp
      ring
    constructor
    · have h3 : 0 ≤ (n - 1) * (d - (n + 1)) ^ 2 / ((n + 1) * d ^ 2) * (σ : ℝ) ^ 4 := by
        positivity
      linarith
    · constructor
      · intro h3
        rw [h3, sub_self] at h2
        have h4 := h2.symm
        have h5 : ((n : ℝ) + 1) * d ^ 2 ≠ 0 := by positivity
        rw [mul_eq_zero, or_iff_left hs4.ne', div_eq_zero_iff, or_iff_left h5, mul_eq_zero,
          or_iff_right hn1.ne', sq_eq_zero_iff] at h4
        linarith
      · rintro rfl
        rw [sub_self] at h2
        rw [← sub_eq_zero, h2]
        simp

end NormalVariance

/-! ### The method of moments is consistent -/

/-- Suppose that `E_θ |X_1|^k < ∞` for every `θ`, that the moment map `μ` is one to one from
`Θ` onto an open set `U ⊆ ℝ^k`, and that its inverse `μ⁻¹ : U → Θ` is continuous. Then the
method of moments estimator `θ̂_n` is strongly consistent for `θ`.

In Lean: `X_0, X_1, ...` is a sequence that is i.i.d. under each `P_θ`, and `g` is a function on
`ℝ^k` that is the inverse of `μ` on its image `U`. -/
@[book "thm:pest-moments-consistent"]
theorem pest_moments_consistent {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω] {k : ℕ}
    (P : Θ → Measure Ω) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : ∀ θ, iIndepFun X (P θ)) (hid : ∀ θ i, IdentDistrib (X i) (X 0) (P θ) (P θ))
    (hk : ∀ θ, Integrable (fun ω => |X 0 ω| ^ k) (P θ)) {μ : Θ → Fin k → ℝ}
    (hμ : ∀ θ j, μ θ j = ∫ ω, X 0 ω ^ ((j : ℕ) + 1) ∂P θ) (hU : IsOpen (Set.range μ))
    {g : (Fin k → ℝ) → Θ} (hg : ∀ θ, g (μ θ) = θ) (hgc : ContinuousOn g (Set.range μ))
    (θ₀ θ : Θ) :
    ∀ᵐ ω ∂P θ, Tendsto (fun n : ℕ => pestMoM μ θ₀ fun i : Fin n => X i ω) atTop (𝓝 θ) := by
  have := (hind θ).isProbabilityMeasure
  have hint : ∀ j : Fin k, Integrable (fun ω => X 0 ω ^ ((j : ℕ) + 1)) (P θ) := by
    intro j
    refine ((integrable_const (1 : ℝ)).add (hk θ)).mono'
      ((hX 0).pow_const _).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [norm_pow, Real.norm_eq_abs]
    change |X 0 ω| ^ ((j : ℕ) + 1) ≤ 1 + |X 0 ω| ^ k
    rcases le_total |X 0 ω| 1 with h | h
    · have h1 := pow_le_one₀ (n := (j : ℕ) + 1) (abs_nonneg (X 0 ω)) h
      have h2 : 0 ≤ |X 0 ω| ^ k := by positivity
      linarith
    · have h1 : |X 0 ω| ^ ((j : ℕ) + 1) ≤ |X 0 ω| ^ k := pow_le_pow_right₀ h j.isLt
      linarith
  have hslln : ∀ j : Fin k, ∀ᵐ ω ∂P θ, Tendsto
      (fun n : ℕ => pestSampleMoment (fun i : Fin n => X i ω) ((j : ℕ) + 1)) atTop
        (𝓝 (μ θ j)) := by
    intro j
    have hp : Measurable fun x : ℝ => x ^ ((j : ℕ) + 1) := by fun_prop
    have h1 := strong_law_ae_real (fun i ω => X i ω ^ ((j : ℕ) + 1)) (hint j)
      (fun a b hab => ((hind θ).indepFun hab).comp hp hp) (fun i => (hid θ i).comp hp)
    filter_upwards [h1] with ω hω
    rw [hμ]
    refine hω.congr fun n => ?_
    rw [pestSampleMoment, descMean, Fin.sum_univ_eq_sum_range fun i => X i ω ^ ((j : ℕ) + 1)]
  filter_upwards [ae_all_iff.2 hslln] with ω hω
  have hlim : Tendsto (fun (n : ℕ) (j : Fin k) =>
      pestSampleMoment (fun i : Fin n => X i ω) ((j : ℕ) + 1)) atTop (𝓝 (μ θ)) :=
    tendsto_pi_nhds.2 hω
  have hnhds : Set.range μ ∈ 𝓝 (μ θ) := hU.mem_nhds ⟨θ, rfl⟩
  have h2 := (hgc.continuousAt hnhds).tendsto.comp hlim
  rw [hg] at h2
  refine h2.congr' ?_
  filter_upwards [hlim.eventually_mem hnhds] with n hn
  have h3 : ∃ θ', μ θ' = fun j : Fin k =>
      pestSampleMoment (fun i : Fin n => X i ω) ((j : ℕ) + 1) := hn
  rw [pestMoM, dite_eq_left h3, Function.comp_apply]
  conv_lhs => rw [← h3.choose_spec]
  exact hg _

/-! ### The theorem of Lehmann and Scheffé -/

section LehmannScheffe

variable {Θ 𝒳 S : Type*} [MeasurableSpace 𝒳] [MeasurableSpace S] {P : PestModel Θ 𝒳}
  [∀ θ, IsProbabilityMeasure (P θ)] {t : 𝒳 → S}

theorem pest_sufficient_lintegral (ht : Measurable t) (hs : PestSufficient P t)
    {f : 𝒳 → ENNReal} (hf : Measurable f) :
    ∃ q : S → ℝ, Measurable q ∧ ∀ θ, ∫⁻ x, f x ∂P θ ≠ ⊤ →
      (P θ)[fun x => (f x).toReal | MeasurableSpace.comap t ‹_›] =ᵐ[P θ] q ∘ t := by
  have hm : MeasurableSpace.comap t ‹_› ≤ ‹MeasurableSpace 𝒳› := ht.comap_le
  refine Measurable.ennreal_induction (motive := fun f => ∃ q : S → ℝ, Measurable q ∧
    ∀ θ, ∫⁻ x, f x ∂P θ ≠ ⊤ →
      (P θ)[fun x => (f x).toReal | MeasurableSpace.comap t ‹_›] =ᵐ[P θ] q ∘ t) ?_ ?_ ?_ hf
  · intro c B hB
    obtain ⟨q, hq, hqθ⟩ := hs B hB
    refine ⟨fun s => c.toReal * q s, hq.const_mul _, fun θ _ => ?_⟩
    have h1 : (fun x => (B.indicator (fun _ => c) x).toReal) =
        c.toReal • B.indicator fun _ => (1 : ℝ) := by
      funext x
      by_cases hx : x ∈ B <;> simp [hx]
    rw [h1]
    filter_upwards [condExp_smul (μ := P θ) c.toReal (B.indicator fun _ => (1 : ℝ))
      (MeasurableSpace.comap t ‹_›), hqθ θ] with x h2 h3
    rw [h2, Pi.smul_apply, h3, smul_eq_mul]
    rfl
  · intro f g _ hf hg ihf ihg
    obtain ⟨q, hq, hqθ⟩ := ihf
    obtain ⟨r, hr, hrθ⟩ := ihg
    refine ⟨fun s => q s + r s, hq.add hr, fun θ hθ => ?_⟩
    have h0 : ∫⁻ x, f x ∂P θ + ∫⁻ x, g x ∂P θ ≠ ⊤ := by
      rw [← lintegral_add_left hf]
      exact hθ
    have hfi := (ENNReal.add_ne_top.1 h0).1
    have hgi := (ENNReal.add_ne_top.1 h0).2
    have h1 : (fun x => ((f + g) x).toReal) =ᵐ[P θ]
        (fun x => (f x).toReal) + fun x => (g x).toReal := by
      filter_upwards [ae_lt_top hf hfi, ae_lt_top hg hgi] with x h2 h3
      exact ENNReal.toReal_add h2.ne h3.ne
    filter_upwards [condExp_congr_ae (m := MeasurableSpace.comap t ‹_›) h1,
      condExp_add (integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfi)
        (integrable_toReal_of_lintegral_ne_top hg.aemeasurable hgi)
        (MeasurableSpace.comap t ‹_›), hqθ θ hfi, hrθ θ hgi] with x h2 h3 h4 h5
    rw [h2, h3, Pi.add_apply, h4, h5]
    rfl
  · intro f hf hmono ih
    beta_reduce at ih
    choose q hq hqθ using ih
    refine ⟨fun s => (⨆ n, ENNReal.ofReal (q n s)).toReal,
      (Measurable.iSup fun n => (hq n).ennreal_ofReal).ennreal_toReal, fun θ hθ => ?_⟩
    set F : 𝒳 → ENNReal := fun x => ⨆ n, f n x with hF
    have hFm : Measurable F := Measurable.iSup hf
    have hle : ∀ n x, f n x ≤ F x := fun n x => le_iSup (fun n => f n x) n
    have hfin : ∀ n, ∫⁻ x, f n x ∂P θ ≠ ⊤ := fun n =>
      ne_top_of_le_ne_top hθ (lintegral_mono (hle n))
    have hFi : Integrable (fun x => (F x).toReal) (P θ) :=
      integrable_toReal_of_lintegral_ne_top hFm.aemeasurable hθ
    have hfi : ∀ n, Integrable (fun x => (f n x).toReal) (P θ) := fun n =>
      integrable_toReal_of_lintegral_ne_top (hf n).aemeasurable (hfin n)
    have hFtop : ∀ᵐ x ∂P θ, F x < ⊤ := ae_lt_top hFm hθ
    -- the conditional expectations of the terms
    set m₁ := MeasurableSpace.comap t ‹_› with hm₁
    have hqa : ∀ᵐ x ∂P θ, ∀ n, ((P θ)[fun x => (f n x).toReal | m₁]) x = q n (t x) :=
      ae_all_iff.2 fun n => hqθ n θ (hfin n)
    have h0 : ∀ᵐ x ∂P θ, ∀ n, 0 ≤ ((P θ)[fun x => (f n x).toReal | m₁]) x :=
      ae_all_iff.2 fun n => condExp_nonneg (ae_of_all _ fun x => ENNReal.toReal_nonneg)
    have hup : ∀ᵐ x ∂P θ, ∀ n, ((P θ)[fun x => (f n x).toReal | m₁]) x ≤
        ((P θ)[fun x => (F x).toReal | m₁]) x := ae_all_iff.2 fun n =>
      condExp_mono (hfi n) hFi (by
        filter_upwards [hFtop] with x hx using ENNReal.toReal_mono hx.ne (hle n x))
    have hmon : ∀ᵐ x ∂P θ, ∀ n, ((P θ)[fun x => (f n x).toReal | m₁]) x ≤
        ((P θ)[fun x => (f (n + 1) x).toReal | m₁]) x := ae_all_iff.2 fun n =>
      condExp_mono (hfi n) (hfi (n + 1)) (by
        filter_upwards [hFtop] with x hx using
          ENNReal.toReal_mono (ne_top_of_le_ne_top hx.ne (hle _ x)) (hmono n.le_succ x))
    set L : 𝒳 → ℝ := fun x => (⨆ n, ENNReal.ofReal (q n (t x))).toReal with hL
    have hlim : ∀ᵐ x ∂P θ, Tendsto (fun n => ((P θ)[fun x => (f n x).toReal | m₁]) x) atTop
        (𝓝 (L x)) := by
      filter_upwards [hqa, h0, hup, hmon] with x h1 h2 h3 h4
      simp only [h1] at h2 h3 h4 ⊢
      have hmo : Monotone fun n => ENNReal.ofReal (q n (t x)) :=
        monotone_nat_of_le_succ fun n => ENNReal.ofReal_le_ofReal (h4 n)
      have hne : (⨆ n, ENNReal.ofReal (q n (t x))) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (iSup_le fun n => ENNReal.ofReal_le_ofReal (h3 n))
      refine ((ENNReal.tendsto_toReal hne).comp (tendsto_atTop_iSup hmo)).congr fun n => ?_
      exact ENNReal.toReal_ofReal (h2 n)
    have hLb : ∀ᵐ x ∂P θ, ‖L x‖ ≤ ((P θ)[fun x => (F x).toReal | m₁]) x := by
      filter_upwards [hlim, hup] with x h1 h2
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact le_of_tendsto' h1 h2
    have hLm : Measurable[m₁] L :=
      (Measurable.iSup fun n => (hq n).ennreal_ofReal).ennreal_toReal.comp
        (comap_measurable t)
    have hLi : Integrable L (P θ) :=
      integrable_condExp.mono' (hLm.mono hm le_rfl).aestronglyMeasurable hLb
    have huniq := tendsto_condExp_unique (m := m₁) (μ := P θ) (fun n x => (f n x).toReal)
      (fun n => (P θ)[fun x => (f n x).toReal | m₁]) (fun x => (F x).toReal) L hfi
      (fun n => integrable_condExp) (by
        filter_upwards [hFtop] with x hx
        exact (ENNReal.tendsto_toReal hx.ne).comp
          (tendsto_atTop_iSup fun a b hab => hmono hab x)) hlim
      (fun x => (F x).toReal) hFi ((P θ)[fun x => (F x).toReal | m₁]) integrable_condExp
      (fun n => by
        filter_upwards [hFtop] with x hx
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono hx.ne (hle n x)) (fun n => by
        filter_upwards [h0, hup] with x h1 h2
        rw [Real.norm_of_nonneg (h1 n)]
        exact h2 n) fun n => (condExp_condExp_of_le le_rfl hm).symm
    rw [condExp_of_stronglyMeasurable hm hLm.stronglyMeasurable hLi] at huniq
    exact huniq

/-- For a sufficient statistic `T`, the conditional expectation of `δ` given `T` is one function
`q(T)` for all `θ`. -/
theorem pest_sufficient_condExp (ht : Measurable t) (hs : PestSufficient P t) {δ : 𝒳 → ℝ}
    (hδ : Measurable δ) (hi : ∀ θ, Integrable δ (P θ)) :
    ∃ q : S → ℝ, Measurable q ∧
      ∀ θ, (P θ)[δ | MeasurableSpace.comap t ‹_›] =ᵐ[P θ] q ∘ t := by
  obtain ⟨q, hq, hqθ⟩ := pest_sufficient_lintegral ht hs hδ.ennreal_ofReal
  obtain ⟨r, hr, hrθ⟩ := pest_sufficient_lintegral ht hs hδ.neg.ennreal_ofReal
  refine ⟨fun s => q s - r s, hq.sub hr, fun θ => ?_⟩
  have h1 : δ = (fun x => (ENNReal.ofReal (δ x)).toReal) -
      fun x => (ENNReal.ofReal ((-δ) x)).toReal := by
    funext x
    simp only [Pi.sub_apply, Pi.neg_apply, ENNReal.toReal_ofReal']
    rcases le_total 0 (δ x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
      ring
  have hfi := (hi θ).lintegral_lt_top.ne
  have hgi := (hi θ).neg.lintegral_lt_top.ne
  have h2 := condExp_sub (integrable_toReal_of_lintegral_ne_top
    hδ.ennreal_ofReal.aemeasurable hfi) (integrable_toReal_of_lintegral_ne_top
    hδ.neg.ennreal_ofReal.aemeasurable hgi) (MeasurableSpace.comap t ‹_›)
  rw [← h1] at h2
  filter_upwards [h2, hqθ θ hfi, hrθ θ hgi] with x h3 h4 h5
  rw [h3, Pi.sub_apply, h4, h5]
  rfl

/-- A conditional expectation has no larger variance, and the two variances are equal only when
the variable is equal to its conditional expectation. -/
theorem pest_condExp_evariance {X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hm : m ≤ m₀) {δ φ : X → ℝ} (hδ2 : MemLp δ 2 μ) (hφ : MemLp φ 2 μ)
    (h2 : μ[δ | m] =ᵐ[μ] φ) :
    evariance φ μ ≤ evariance δ μ ∧ (evariance δ μ = evariance φ μ → δ =ᵐ[μ] φ) := by
  have h3 := integral_condVar_add_variance_condExp hm hδ2
  rw [variance_congr h2] at h3
  have h4 : 0 ≤ ∫ x, condVar m δ μ x ∂μ :=
    integral_nonneg_of_ae (condExp_nonneg (ae_of_all _ fun x => sq_nonneg _))
  rw [← ofReal_variance hδ2, ← ofReal_variance hφ]
  refine ⟨ENNReal.ofReal_le_ofReal (by linarith), fun h5 => ?_⟩
  rw [ENNReal.ofReal_eq_ofReal_iff (variance_nonneg _ _) (variance_nonneg _ _)] at h5
  have h6 : ∫ x, condVar m δ μ x ∂μ = 0 := by linarith
  have h7 : MemLp (δ - μ[δ | m]) 2 μ := hδ2.sub (hδ2.condExp one_le_two)
  rw [condVar, integral_condExp hm] at h6
  obtain ⟨r, hr⟩ : ∃ r, r = δ - μ[δ | m] := ⟨_, rfl⟩
  rw [← hr] at h6 h7
  have h8 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg (r x))
    h7.integrable_sq).1 h6
  filter_upwards [h8, h2] with x h9 h10
  have h11 : r x = 0 := by simpa using h9
  rw [hr, Pi.sub_apply, h10] at h11
  exact sub_eq_zero.1 h11

/-- Let `T` be a complete sufficient statistic, and let `ψ(T)` be an unbiased estimator of
`g(θ)` with `E_θ ψ(T)² < ∞` for all `θ`. Then `ψ(T)` is a minimum variance unbiased estimator
of `g(θ)`. It is the only one: any unbiased estimator with the same variance at every `θ`
equals `ψ(T)` with probability 1.

In Lean: `evariance` is the variance with the value `∞` for an estimator that has no second
moment, so `δ` is any unbiased estimator with a mean. The uniqueness holds at each `θ` at which
the variances are equal. -/
@[book "thm:pest-lehmann-scheffe"]
theorem pest_lehmann_scheffe (ht : Measurable t) (hs : PestSufficient P t)
    (hc : PestComplete P t) {g : Θ → ℝ} {ψ : S → ℝ} (hψ2 : ∀ θ, MemLp (ψ ∘ t) 2 (P θ))
    (hψu : PestUnbiased P (ψ ∘ t) g) {δ : 𝒳 → ℝ} (hδ : Measurable δ)
    (hδi : ∀ θ, Integrable δ (P θ)) (hδu : PestUnbiased P δ g) (θ : Θ) :
    evariance (ψ ∘ t) (P θ) ≤ evariance δ (P θ) ∧
      (evariance δ (P θ) = evariance (ψ ∘ t) (P θ) → δ =ᵐ[P θ] ψ ∘ t) := by
  have hm : MeasurableSpace.comap t ‹_› ≤ ‹MeasurableSpace 𝒳› := ht.comap_le
  obtain ⟨q, _, hqθ⟩ := pest_sufficient_condExp ht hs hδ hδi
  have hqi : ∀ θ, Integrable (q ∘ t) (P θ) := fun θ => integrable_condExp.congr (hqθ θ)
  have hψi : ∀ θ, Integrable (ψ ∘ t) (P θ) := fun θ => (hψ2 θ).integrable one_le_two
  have h1 := hc (fun s => q s - ψ s) (fun θ => (hqi θ).sub (hψi θ)) (fun θ => by
    have h2 : ∫ x, (q ∘ t) x ∂P θ = ∫ x, δ x ∂P θ := by
      rw [← integral_congr_ae (hqθ θ), integral_condExp hm]
    have h3 := hδu θ
    have h4 := hψu θ
    unfold pestBias at h3 h4
    have h5 := integral_sub (hqi θ) (hψi θ)
    refine Eq.trans h5 ?_
    rw [h2]
    linarith) θ
  have h2 : (P θ)[δ | MeasurableSpace.comap t ‹_›] =ᵐ[P θ] ψ ∘ t := by
    filter_upwards [hqθ θ, h1] with x h3 h4
    rw [h3]
    exact sub_eq_zero.1 h4
  by_cases hδ2 : MemLp δ 2 (P θ)
  · exact pest_condExp_evariance hm hδ2 (hψ2 θ) h2
  · rw [evariance_eq_top hδ.aestronglyMeasurable hδ2]
    exact ⟨le_top, fun h => absurd h.symm (evariance_ne_top (hψ2 θ))⟩

end LehmannScheffe

end

end

end Math3.P2
