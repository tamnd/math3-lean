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
import Math3.P2.Ch01DescriptiveStatistics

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

Not stated here: the mean squared errors of the estimators of a normal variance, the estimators
from the maximum, the consistency of the method of moments, the moments of an exponential
family from the log-normalizer, the theorem of Lehmann and Scheffé, and the efficiency of the
median against the mean.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P2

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
noncomputable def pestBias (P : PestModel Θ 𝒳) (t : 𝒳 → ℝ) (g : Θ → ℝ) (θ : Θ) : ℝ :=
  ∫ x, t x ∂P θ - g θ

/-- The estimator `t` is **unbiased** for `g` when its bias is `0` at every `θ`. -/
@[book "def:pest-bias"]
def PestUnbiased (P : PestModel Θ 𝒳) (t : 𝒳 → ℝ) (g : Θ → ℝ) : Prop :=
  ∀ θ, pestBias P t g θ = 0

/-- The **mean squared error** of an estimator `T` of `g(θ)` is the function
`MSE_T(θ) = E_θ (T - g(θ))²`, `θ ∈ Θ`. -/
@[book "def:pest-mse"]
noncomputable def pestMse (P : PestModel Θ 𝒳) (t : 𝒳 → ℝ) (g : Θ → ℝ) (θ : Θ) : ℝ :=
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

In Lean: the first sentence, for `(T_n - g(θ))²` integrable. The second sentence is not
stated. -/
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

In Lean: the first sentence. The theorem `pest_continuous_map_ae` gives almost sure
convergence. The case of more sequences is not stated. -/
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
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le _)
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
noncomputable def pestMoM {Θ : Type*} {k n : ℕ} (μ : Θ → Fin k → ℝ) (θ₀ : Θ)
    (x : Fin n → ℝ) : Θ :=
  if h : ∃ θ, μ θ = fun j => pestSampleMoment x (j + 1) then h.choose else θ₀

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
noncomputable def pestCondProb (f : Θ → 𝒳 → ℝ) (t : 𝒳 → S) (θ : Θ) (x : 𝒳) : ℝ :=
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
sufficiency in the form `PestSufficientMass`. The case of densities is not stated. -/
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
`pestLogNormalizer`, for densities on `ℝ`. -/
@[book "def:pest-exponential-family"]
def PestExpFamily {Θ 𝒳 : Type*} (k : ℕ) (f : Θ → 𝒳 → ℝ) : Prop :=
  ∃ (h : 𝒳 → ℝ) (T : Fin k → 𝒳 → ℝ) (η : Fin k → Θ → ℝ) (B : Θ → ℝ),
    (∀ x, 0 ≤ h x) ∧ ∀ x θ, f θ x = h x * Real.exp (∑ j, η j θ * T j x - B θ)

/-- The **log-normalizer** `A(η) = ln ∫ h(x) e^{η · T(x)} dx` of a family of densities on `ℝ` in
natural form. -/
@[book "def:pest-exponential-family"]
noncomputable def pestLogNormalizer {k : ℕ} (h : ℝ → ℝ) (T : Fin k → ℝ → ℝ) (η : Fin k → ℝ) :
    ℝ :=
  Real.log (∫ x, h x * Real.exp (∑ j, η j * T j x))

/-- Let `X_1, ..., X_n` be a sample from a `k`-parameter exponential family. Then the sample
has the joint function
`∏ f(x_i; θ) = (∏ h(x_i)) exp(∑_j η_j(θ) ∑_i T_j(x_i) - n B(θ))`, and the vector of sums
`(∑_i T_1(X_i), ..., ∑_i T_k(X_i))` is sufficient for `θ`.

In Lean: the joint function. The sufficiency follows from the factorization theorem and is
not stated here. -/
@[book "prop:pest-expfam-sufficient"]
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

In Lean: parts 1 and 2, for one `θ`, with `δ*` the conditional expectation of `δ` under `P θ`
given a sub-σ-algebra `m`, such as the σ-algebra of `T`. Sufficiency makes `δ*` the same for
all `θ`; the equations hold for each `θ` without it. Part 3 is not stated. -/
@[book "thm:pest-rao-blackwell"]
theorem pest_rao_blackwell {Θ 𝒳 : Type*} [m₀ : MeasurableSpace 𝒳] (P : PestModel Θ 𝒳)
    (g : Θ → ℝ) (θ : Θ) [IsProbabilityMeasure (P θ)] {m : MeasurableSpace 𝒳} (hm : m ≤ m₀)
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

end Math3.P2
