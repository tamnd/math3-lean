/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.UnitInterval
import Math3.P4.Ch01KolmogorovExtension

/-!
# P4 Chapter 9: Gaussian processes

This module states and proves results of Chapter 9 of the volume P4.

* Covariance functions: the covariance of a process is one, each one has a Gaussian process,
  and sums, products, limits and transforms of them are again covariance functions.
* The Cholesky factor of the program `Factor`.
* The variogram identity and continuity in mean square.
* Stationary and weakly stationary processes, and the spectral measure as a predicate.
* The Ornstein-Uhlenbeck process from a time change of a Brownian motion.
* The Brownian bridge `B_t - t B_1` and its independence of `B_1`.
* Fractional Brownian motion and the covariance of its increments.
* The programs for the posterior mean and variance and for the fit of the parameters.

Not stated here: the spectral theorem of Bochner, the theorem of Doob on stationary Gaussian
Markov processes, the theorem of Mercer, the Karhunen-Loeve expansion and the posterior law of
a Gaussian process given observations.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P4

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

section CovarianceFunction

variable {T : Type*}

/-- **Definition (covariance function).** Let `T` be a nonempty set. A function
`K : T × T → ℝ` is a covariance function on `T` if `K(s, t) = K(t, s)` for all `s, t ∈ T`, and
`∑_{i=1}^n ∑_{j=1}^n a_i a_j K(t_i, t_j) ≥ 0` for all `n ≥ 1`, all `t_1, …, t_n ∈ T` and all
real `a_1, …, a_n`.

In Lean: the points and the numbers are indexed by `Fin n`; the case `n = 0` is trivial. The
set `T` may be empty. `IsCovarianceFunctionBook.posSemidef` shows that each matrix
`(K(s, t))_{s, t ∈ J}` is positive semidefinite. -/
@[book "def:gpr-covariance-function"]
def IsCovarianceFunctionBook (K : T → T → ℝ) : Prop :=
  (∀ s t, K s t = K t s) ∧
    ∀ (n : ℕ) (t : Fin n → T) (a : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, a i * a j * K (t i) (t j)

theorem IsCovarianceFunctionBook.sum_nonneg {K : T → T → ℝ} (hK : IsCovarianceFunctionBook K)
    {ι : Type*} [Fintype ι] (t : ι → T) (a : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * K (t i) (t j) := by
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (ι ≃ Fin n) := ⟨_, ⟨Fintype.equivFin ι⟩⟩
  refine (hK.2 n (t ∘ e.symm) (a ∘ e.symm)).trans_eq ?_
  refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
  refine Fintype.sum_equiv e _ _ fun j ↦ ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

theorem IsCovarianceFunctionBook.posSemidef {K : T → T → ℝ}
    (hK : IsCovarianceFunctionBook K) (J : Finset T) :
    (Matrix.of fun s t : J ↦ K s t).PosSemidef := by
  refine ⟨Matrix.IsHermitian.ext fun i j ↦ ?_, fun x ↦ ?_⟩
  · simp only [Matrix.of_apply, star_trivial]
    exact hK.1 _ _
  · refine (hK.sum_nonneg (fun i : J ↦ (i : T)) x).trans_eq ?_
    rw [Finsupp.sum_fintype]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.of_apply, star_trivial]
        ring
      · intro j
        simp
    · intro i
      simp

theorem IsCovarianceFunctionBook.posSemidef_fin {K : T → T → ℝ}
    (hK : IsCovarianceFunctionBook K) (n : ℕ) (t : Fin n → T) :
    (Matrix.of fun i j : Fin n ↦ K (t i) (t j)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ ?_) fun x ↦ ?_
  · simp only [Matrix.of_apply, star_trivial]
    exact hK.1 _ _
  · refine (hK.2 n t x).trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The product of two covariance functions is a covariance function. This is the Schur
product theorem `Matrix.PosSemidef.hadamard` on the matrices `(K_i(t_a, t_b))_{a, b}`. -/
theorem IsCovarianceFunctionBook.mul {K₁ K₂ : T → T → ℝ} (h₁ : IsCovarianceFunctionBook K₁)
    (h₂ : IsCovarianceFunctionBook K₂) :
    IsCovarianceFunctionBook fun s t ↦ K₁ s t * K₂ s t := by
  refine ⟨fun s t ↦ by beta_reduce; rw [h₁.1 s t, h₂.1 s t], fun n t c ↦ ?_⟩
  have h := ((h₁.posSemidef_fin n t).hadamard (h₂.posSemidef_fin n t)).dotProduct_mulVec_nonneg c
  refine h.trans_eq ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, Matrix.of_apply, Pi.star_apply,
    star_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Theorem (covariance functions and Gaussian processes).** Let `T` be a nonempty set.
1. If `(X_t)_{t ∈ T}` is a real process with `E[X_t^2] < ∞` for all `t`, then
`K(s, t) = Cov(X_s, X_t)` is a covariance function. 2. For each covariance function `K` on `T`
and each `m : T → ℝ`, there is a Gaussian process with the mean `m` and the covariance `K`. All
such processes have the same finite-dimensional distributions.

In Lean: a Gaussian process with the mean `m` and the covariance `K` is given by its
finite-dimensional laws `N(m_J, K_J)`, which are `gaussianFamilyBook m K J` of Chapter 1. Part 2
gives the law `μ` on `T → ℝ` of the process, the projective limit of these laws, and it is
unique. -/
@[book "thm:gpr-existence"]
theorem gpr_existence_book [DecidableEq T] :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : T → Ω → ℝ),
      (∀ t, MemLp (X t) 2 P) → IsCovarianceFunctionBook fun s t ↦ cov[X s, X t; P]) ∧
    ∀ (m : T → ℝ) (K : T → T → ℝ), IsCovarianceFunctionBook K →
      ∃! μ : Measure (T → ℝ), IsProbabilityMeasure μ ∧
        IsProjectiveLimit μ (gaussianFamilyBook m K) := by
  refine ⟨fun P _ X hX ↦ ⟨fun s t ↦ covariance_comm _ _, fun n t a ↦ ?_⟩, fun m K hK ↦ ?_⟩
  · have hY : ∀ i, MemLp (fun ω ↦ a i * X (t i) ω) 2 P := fun i ↦ (hX (t i)).const_mul (a i)
    have h := covariance_fun_sum_fun_sum hY hY
    simp only [covariance_const_mul_left, covariance_const_mul_right] at h
    have h0 : 0 ≤ cov[fun ω ↦ ∑ i, a i * X (t i) ω, fun ω ↦ ∑ i, a i * X (t i) ω; P] := by
      rw [covariance]
      exact integral_nonneg fun ω ↦ mul_self_nonneg _
    rw [h] at h0
    refine h0.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    ring
  · have : ∀ J, IsProbabilityMeasure (gaussianFamilyBook m K J) := fun J ↦ by
      unfold gaussianFamilyBook
      infer_instance
    exact kolmogorov_extension_book _ (gaussian_consistent_book m K hK.posSemidef)

/-- **Proposition (new covariance functions from old).** Let `K_1` and `K_2` be covariance
functions on `T`. 1. `a K_1 + b K_2` is a covariance function for all `a, b ≥ 0`. 2. The
product `K_1(s, t) K_2(s, t)` is a covariance function. 3. If covariance functions `K_n`
converge at each point `(s, t)` to a finite limit `K(s, t)`, then `K` is a covariance function.
4. For each `f : T → ℝ`, the function `f(s) K_1(s, t) f(t)` is a covariance function on `T`.
For each map `g : S → T`, the function `K_1(g(s), g(t))` is a covariance function on `S`.

In Lean: the parts in the order of the book, and part 4 is two statements. Part 2 is
`IsCovarianceFunctionBook.mul`, which uses the Schur product theorem
`Matrix.PosSemidef.hadamard` of Mathlib. -/
@[book "prop:gpr-closure"]
theorem gpr_closure_book {K₁ K₂ : T → T → ℝ} (h₁ : IsCovarianceFunctionBook K₁)
    (h₂ : IsCovarianceFunctionBook K₂) :
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IsCovarianceFunctionBook fun s t ↦ a * K₁ s t + b * K₂ s t) ∧
    (IsCovarianceFunctionBook fun s t ↦ K₁ s t * K₂ s t) ∧
    (∀ (Kn : ℕ → T → T → ℝ) (K : T → T → ℝ), (∀ n, IsCovarianceFunctionBook (Kn n)) →
      (∀ s t, Tendsto (fun n ↦ Kn n s t) atTop (𝓝 (K s t))) → IsCovarianceFunctionBook K) ∧
    (∀ f : T → ℝ, IsCovarianceFunctionBook fun s t ↦ f s * K₁ s t * f t) ∧
    (∀ {S : Type*} (g : S → T), IsCovarianceFunctionBook fun s t ↦ K₁ (g s) (g t)) := by
  refine ⟨fun a b ha hb ↦ ⟨fun s t ↦ by beta_reduce; rw [h₁.1 s t, h₂.1 s t], fun n t c ↦ ?_⟩,
    h₁.mul h₂, fun Kn K hn hK ↦ ⟨fun s t ↦ tendsto_nhds_unique (hK s t) ?_, fun n t c ↦ ?_⟩,
    fun f ↦ ⟨fun s t ↦ by beta_reduce; rw [h₁.1 s t]; ring, fun n t c ↦ ?_⟩,
    fun g ↦ ⟨fun s t ↦ h₁.1 _ _, fun n t c ↦ h₁.2 n (g ∘ t) c⟩⟩
  · have e : ∑ i, ∑ j, c i * c j * (a * K₁ (t i) (t j) + b * K₂ (t i) (t j)) =
        a * ∑ i, ∑ j, c i * c j * K₁ (t i) (t j) + b * ∑ i, ∑ j, c i * c j * K₂ (t i) (t j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e]
    exact add_nonneg (mul_nonneg ha (h₁.2 n t c)) (mul_nonneg hb (h₂.2 n t c))
  · exact (hK t s).congr fun k ↦ (hn k).1 t s
  · have hl : Tendsto (fun k ↦ ∑ i, ∑ j, c i * c j * Kn k (t i) (t j)) atTop
        (𝓝 (∑ i, ∑ j, c i * c j * K (t i) (t j))) :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
        (hK (t i) (t j)).const_mul _
    exact ge_of_tendsto' hl fun k ↦ (hn k).2 n t c
  · refine (h₁.2 n t fun i ↦ c i * f (t i)).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    dsimp only
    ring

end CovarianceFunction

section Factor

/-- The entry `L_{ij}` of the factor of `Factor` for `j ≤ i`, and `0` for `j > i`. Here `s` is
`K_{ij} - ∑_{k<j} L_{ik} L_{jk}`. -/
noncomputable def factorEntryBook (K : ℕ → ℕ → ℝ) (tol : ℝ) (i j : ℕ) : ℝ :=
  if _hji : j ≤ i then
    if _hlt : j < i then
      if 0 < factorEntryBook K tol j j then
        (K i j - ∑ k ∈ range j, if _hk : k < j then
          factorEntryBook K tol i k * factorEntryBook K tol j k else 0) /
          factorEntryBook K tol j j
      else 0
    else
      if tol < K i j - ∑ k ∈ range j, (if _hk : k < j then
          factorEntryBook K tol i k * factorEntryBook K tol j k else 0) then
        Real.sqrt (K i j - ∑ k ∈ range j, if _hk : k < j then
          factorEntryBook K tol i k * factorEntryBook K tol j k else 0)
      else 0
  else 0
termination_by i + j
decreasing_by all_goals omega

/-- The test of `Factor`: no pivot `K_{ii} - ∑_{k<i} L_{ik}^2` is below `-tol`. -/
def factorOkBook (K : ℕ → ℕ → ℝ) (tol : ℝ) (n : ℕ) : Prop :=
  ∀ i < n, -tol ≤ K i i - ∑ k ∈ range i, factorEntryBook K tol i k * factorEntryBook K tol i k

open Classical in
/-- **Algorithm (Cholesky factor).** The function `Factor` accepts semidefinite matrices. In
floating point a zero pivot comes out as a small number, often negative, so pivots up to a
tolerance count as `0`. The cost is about `n^3/6` multiplications. `Factor` returns a lower
triangular `L` with `L Lᵀ = K` for a symmetric positive semidefinite `K`. A pivot of size at
most `tol` counts as `0` and gives a zero column.

In Lean: the entries of `L` are `factorEntryBook K tol i j`, by the recursion of the loop, and
the value is `none` when `Factor` returns its error. `factorBook_spec` shows that `L` is lower
triangular with a nonnegative diagonal. This is partial: `L Lᵀ = K` is not proved. With the
square root of `K` in place of `L`, the law of `m + √K z` is `N(m, K)` by
`gaussian_sample_book` of Chapter 1. -/
@[book "alg:gpr-sample"]
noncomputable def factorBook (K : ℕ → ℕ → ℝ) (tol : ℝ) (n : ℕ) :
    Option (Matrix (Fin n) (Fin n) ℝ) :=
  if factorOkBook K tol n then some (Matrix.of fun i j ↦ factorEntryBook K tol i j) else none

theorem factorEntryBook_of_lt (K : ℕ → ℕ → ℝ) (tol : ℝ) {i j : ℕ} (h : i < j) :
    factorEntryBook K tol i j = 0 := by
  rw [factorEntryBook]
  simp only [show ¬j ≤ i from not_le.2 h, ↓reduceDIte]

theorem factorEntryBook_diag_nonneg (K : ℕ → ℕ → ℝ) (tol : ℝ) (i : ℕ) :
    0 ≤ factorEntryBook K tol i i := by
  rw [factorEntryBook]
  simp only [le_refl, ↓reduceDIte, lt_self_iff_false]
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

theorem factorBook_spec (K : ℕ → ℕ → ℝ) (tol : ℝ) (n : ℕ) {L : Matrix (Fin n) (Fin n) ℝ}
    (h : factorBook K tol n = some L) :
    (∀ i j : Fin n, i < j → L i j = 0) ∧ ∀ i : Fin n, 0 ≤ L i i := by
  rw [factorBook] at h
  split_ifs at h
  obtain rfl := Option.some_injective _ h
  exact ⟨fun i j hij ↦ factorEntryBook_of_lt K tol hij, fun i ↦ factorEntryBook_diag_nonneg K tol i⟩

end Factor

section MeanSquare

variable {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The variogram identity `E[(X_s - X_t)^2] = K(s, s) - 2 K(s, t) + K(t, t)` for a centered
process with `E[X_t^2] < ∞`. -/
theorem variogram_book {X : T → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P) (hc : ∀ t, P[X t] = 0)
    (s t : T) : ∫ ω, (X s ω - X t ω) ^ 2 ∂P =
      cov[X s, X s; P] - 2 * cov[X s, X t; P] + cov[X t, X t; P] := by
  have hZ : P[X s - X t] = 0 := by
    rw [integral_sub' ((hX s).integrable one_le_two) ((hX t).integrable one_le_two), hc s, hc t,
      sub_zero]
  have h1 : cov[X s - X t, X s - X t; P] = ∫ ω, (X s ω - X t ω) ^ 2 ∂P := by
    rw [covariance, hZ]
    simp only [Pi.sub_apply, sub_zero, sq]
  rw [← h1, covariance_sub_sub (hX s) (hX t) (hX s) (hX t), covariance_comm (X t) (X s)]
  ring

/-- **Lemma (continuity in mean square).** Let `(X_t)` be a centered process on an interval `T`
with `E[X_t^2] < ∞` and the covariance `K`. Then
`E[(X_s - X_t)^2] = K(s, s) - 2 K(s, t) + K(t, t)`. If `K` is continuous at each point `(t, t)`,
then `E[(X_s - X_t)^2] → 0` as `s → t`, for each `t`. Conversely, if this holds for each `t`,
then `K` is continuous on `T × T`.

In Lean: `T` is any topological space, and `K(s, t)` is `cov[X s, X t; P]`. The first part is
`variogram_book`. This is partial: the converse is not proved. -/
@[book "lem:gpr-mean-square"]
theorem gpr_mean_square_book [TopologicalSpace T] {X : T → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P)
    (hc : ∀ t, P[X t] = 0) :
    (∀ s t, ∫ ω, (X s ω - X t ω) ^ 2 ∂P =
      cov[X s, X s; P] - 2 * cov[X s, X t; P] + cov[X t, X t; P]) ∧
    ∀ t, ContinuousAt (fun p : T × T ↦ cov[X p.1, X p.2; P]) (t, t) →
      Tendsto (fun s ↦ ∫ ω, (X s ω - X t ω) ^ 2 ∂P) (𝓝 t) (𝓝 0) := by
  refine ⟨variogram_book hX hc, fun t hK ↦ ?_⟩
  have hd : Tendsto (fun s : T ↦ (s, s)) (𝓝 t) (𝓝 (t, t)) := tendsto_id.prodMk_nhds tendsto_id
  have hl : Tendsto (fun s : T ↦ (s, t)) (𝓝 t) (𝓝 (t, t)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h1 : Tendsto (fun s ↦ cov[X s, X s; P]) (𝓝 t) (𝓝 (cov[X t, X t; P])) := by
    have h := hK.tendsto.comp hd
    simp only [Function.comp_def] at h
    exact h
  have h2 : Tendsto (fun s ↦ cov[X s, X t; P]) (𝓝 t) (𝓝 (cov[X t, X t; P])) := by
    have h := hK.tendsto.comp hl
    simp only [Function.comp_def] at h
    exact h
  have h3 : Tendsto (fun s ↦ cov[X s, X s; P] - 2 * cov[X s, X t; P] + cov[X t, X t; P]) (𝓝 t)
      (𝓝 (cov[X t, X t; P] - 2 * cov[X t, X t; P] + cov[X t, X t; P])) :=
    (h1.sub (h2.const_mul 2)).add tendsto_const_nhds
  rw [show cov[X t, X t; P] - 2 * cov[X t, X t; P] + cov[X t, X t; P] = 0 by ring] at h3
  exact h3.congr fun s ↦ (variogram_book hX hc s t).symm

end MeanSquare

section Stationary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Definition (stationary process).** A process `(X_t)_{t ∈ T}` is stationary if for all
`n`, all `t_1, …, t_n ∈ T` and all `h` with `t_i + h ∈ T` for each `i`, the vectors
`(X_{t_1 + h}, …, X_{t_n + h})` and `(X_{t_1}, …, X_{t_n})` have the same law. It is also
called strictly stationary.

In Lean: the index set `T` is `ℝ`, and the points are indexed by `Fin n`. -/
@[book "def:gpr-stationary"]
def IsStationaryBook (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ) (h : ℝ),
    IdentDistrib (fun ω i ↦ X (t i + h) ω) (fun ω i ↦ X (t i) ω) P P

/-- **Definition (weakly stationary process).** A real process `(X_t)_{t ∈ T}` is weakly
stationary if `E[X_t^2] < ∞` for all `t`, the mean `E[X_t]` does not depend on `t`, and
`Cov(X_s, X_t) = r(t - s)` for a function `r` of the difference.

In Lean: the index set `T` is `ℝ`. -/
@[book "def:gpr-weakly-stationary"]
def IsWeaklyStationaryBook (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  (∀ t, MemLp (X t) 2 P) ∧ (∃ c, ∀ t, P[X t] = c) ∧
    ∃ r : ℝ → ℝ, ∀ s t, cov[X s, X t; P] = r (t - s)

/-- **Proposition (strict and weak stationarity).** 1. A stationary process with
`E[X_t^2] < ∞` is weakly stationary. 2. A weakly stationary Gaussian process is stationary.

In Lean: part 1, with `r(u) = Cov(X_0, X_u)`. This is partial: part 2 is not proved. -/
@[book "prop:gpr-stationary"]
theorem gpr_stationary_book {X : ℝ → Ω → ℝ} (hS : IsStationaryBook X P)
    (hX : ∀ t, MemLp (X t) 2 P) : IsWeaklyStationaryBook X P := by
  refine ⟨hX, ⟨P[X 0], fun t ↦ ?_⟩, ⟨fun u ↦ cov[X 0, X u; P], fun s t ↦ ?_⟩⟩
  · have h := (hS 1 ![0] t).comp (measurable_pi_apply 0)
    simp only [Function.comp_def, Matrix.cons_val_fin_one, zero_add] at h
    exact h.integral_eq
  · have h := hS 2 ![s, t] (-s)
    have hm1 : AEMeasurable (fun ω (i : Fin 2) ↦ X (![s, t] i + -s) ω) P := h.aemeasurable_fst
    have hm2 : AEMeasurable (fun ω (i : Fin 2) ↦ X (![s, t] i) ω) P := h.aemeasurable_snd
    have e1 := covariance_map (μ := P) (X := fun x : Fin 2 → ℝ ↦ x 0) (Y := fun x ↦ x 1)
      (Measurable.aestronglyMeasurable (by fun_prop))
      (Measurable.aestronglyMeasurable (by fun_prop)) hm1
    have e2 := covariance_map (μ := P) (X := fun x : Fin 2 → ℝ ↦ x 0) (Y := fun x ↦ x 1)
      (Measurable.aestronglyMeasurable (by fun_prop))
      (Measurable.aestronglyMeasurable (by fun_prop)) hm2
    rw [h.map_eq] at e1
    rw [e1] at e2
    simp only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ← sub_eq_add_neg, sub_self] at e2
    exact e2.symm

/-- **Definition (spectral measure).** Let `X` be a weakly stationary process on `ℝ` with a
continuous covariance `r`. The spectral measure of `X` is the measure `μ` of the spectral
theorem: a finite symmetric Borel measure with `r(t) = ∫ cos(t x) μ(dx)`. If it has a density
`f`, then `f` is the spectral density of `X`.

In Lean: a predicate on `r` and `μ`. The spectral theorem, which gives that `μ` exists and is
unique, is not stated here. `IsSpectralDensityBook r f` says that `f` is the density of a
spectral measure. -/
@[book "def:gpr-spectral-measure"]
def IsSpectralMeasureBook (r : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ μ.map (fun x ↦ -x) = μ ∧ ∀ t, r t = ∫ x, Real.cos (t * x) ∂μ

/-- The function `f ≥ 0` is a spectral density of `r`. -/
def IsSpectralDensityBook (r : ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ IsSpectralMeasureBook r (volume.withDensity fun x ↦ ENNReal.ofReal (f x))

end Stationary

section OU

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Definition (Ornstein-Uhlenbeck process).** Let `σ > 0` and `λ > 0`, and let `T` be
`[0, ∞)` or `ℝ`. An Ornstein-Uhlenbeck process with the variance `σ^2` and the rate `λ` is a
centered Gaussian process `(X_t)_{t ∈ T}` with `Cov(X_s, X_t) = σ^2 e^{-λ |s - t|}`.

In Lean: the index set `T` is `ℝ`, and the rate `λ` is `rate`. -/
@[book "def:gpr-ou"]
def IsOUBook (σ rate : ℝ) (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  0 < σ ∧ 0 < rate ∧ IsGaussianProcess X P ∧ (∀ t, P[X t] = 0) ∧
    ∀ s t, cov[X s, X t; P] = σ ^ 2 * Real.exp (-rate * |s - t|)

/-- **Proposition (two descriptions).** 1. Let `B` be a Brownian motion, `σ > 0` and `λ > 0`.
Then `X_t = σ e^{-λ t} B(e^{2 λ t})` for `t ∈ ℝ` is an Ornstein-Uhlenbeck process, and almost
surely its paths are continuous. 2. Let `X` be an Ornstein-Uhlenbeck process on `T`, let
`s ∈ T` and `h > 0`. Then `X_{s+h} = e^{-λ h} X_s + W` with
`W ∼ N(0, σ^2 (1 - e^{-2 λ h}))` independent of `F_s`, so `X` has the Markov property.

In Lean: part 1 for a pre-Brownian motion `B`, which is the law part of a Brownian motion.
This is partial: the continuity of the paths and part 2 are not proved. -/
@[book "prop:gpr-ou-time-change"]
theorem gpr_ou_time_change_book {σ rate : ℝ} (hσ : 0 < σ) (hr : 0 < rate)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    IsOUBook σ rate
      (fun t ω ↦ σ * Real.exp (-rate * t) * B (Real.toNNReal (Real.exp (2 * rate * t))) ω) P := by
  refine ⟨hσ, hr, ?_, fun t ↦ ?_, fun s t ↦ ?_⟩
  · exact ((hB.isGaussianProcess.comp_right fun t : ℝ ↦
      Real.toNNReal (Real.exp (2 * rate * t))).smul fun t ↦ σ * Real.exp (-rate * t)).congr
      fun t ↦ ae_of_all _ fun ω ↦ rfl
  · change ∫ ω, σ * Real.exp (-rate * t) * B _ ω ∂P = 0
    rw [integral_const_mul, hB.integral_eval, mul_zero]
  · change cov[fun ω ↦ σ * Real.exp (-rate * s) * B _ ω,
      fun ω ↦ σ * Real.exp (-rate * t) * B _ ω; P] = _
    rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eval,
      NNReal.coe_min, Real.coe_toNNReal _ (Real.exp_pos _).le,
      Real.coe_toNNReal _ (Real.exp_pos _).le]
    rcases le_total s t with h | h
    · rw [min_eq_left (Real.exp_le_exp.2 (by nlinarith)), abs_of_nonpos (sub_nonpos.2 h),
        show σ * Real.exp (-rate * s) * (σ * Real.exp (-rate * t) * Real.exp (2 * rate * s)) =
          σ ^ 2 * (Real.exp (-rate * s) * Real.exp (-rate * t) * Real.exp (2 * rate * s)) by ring,
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    · rw [min_eq_right (Real.exp_le_exp.2 (by nlinarith)), abs_of_nonneg (sub_nonneg.2 h),
        show σ * Real.exp (-rate * s) * (σ * Real.exp (-rate * t) * Real.exp (2 * rate * t)) =
          σ ^ 2 * (Real.exp (-rate * s) * Real.exp (-rate * t) * Real.exp (2 * rate * t)) by ring,
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

end OU

section Bridge

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A time `t ∈ [0, 1]` as a time in `[0, ∞)`. -/
def unitToNNRealBook (t : unitInterval) : ℝ≥0 := ⟨t, t.2.1⟩

theorem coe_unitToNNRealBook (t : unitInterval) : (unitToNNRealBook t : ℝ) = t := rfl

/-- **Definition (Brownian bridge).** A Brownian bridge is a centered Gaussian process
`(X_t)_{0 ≤ t ≤ 1}` with the covariance `min(s, t) - st` whose paths are almost surely
continuous.

In Lean: the index set is `unitInterval`. -/
@[book "def:gpr-bridge"]
def IsBrownianBridgeBook (X : unitInterval → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsGaussianProcess X P ∧ (∀ t, P[X t] = 0) ∧
    (∀ s t, cov[X s, X t; P] = min (s : ℝ) t - s * t) ∧ ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω

/-- The process `X_t = B_t - t B_1` for `0 ≤ t ≤ 1`. -/
def bridgeOfBook (B : ℝ≥0 → Ω → ℝ) (t : unitInterval) (ω : Ω) : ℝ :=
  B (unitToNNRealBook t) ω - t * B 1 ω

/-- **Proposition (the bridge as conditioned Brownian motion).** Let `B` be a Brownian motion,
and `X_t = B_t - t B_1` for `0 ≤ t ≤ 1`. 1. `X` is a Brownian bridge, and it is independent of
`B_1`. 2. For `y ∈ ℝ` let `Q_y` be the law of the path `(X_t + t y)_{0 ≤ t ≤ 1}`. Then
`y ↦ Q_y` is a regular conditional law of `(B_t)_{0 ≤ t ≤ 1}` given `B_1`. 3. For
`t_1, …, t_n ∈ [0, 1]`, the conditional law of `(B_{t_1}, …, B_{t_n})` given `|B_1| ≤ ε`
converges weakly to the law of `(X_{t_1}, …, X_{t_n})` as `ε → 0`.

In Lean: part 1 for a pre-Brownian motion `B`: `X` is a centered Gaussian process with the
covariance `min(s, t) - st`, and `X` is independent of `B_1`. This is partial: the continuity
of the paths and parts 2 and 3 are not proved. -/
@[book "prop:gpr-bridge"]
theorem gpr_bridge_book {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    IsGaussianProcess (bridgeOfBook B) P ∧ (∀ t, P[bridgeOfBook B t] = 0) ∧
      (∀ s t, cov[bridgeOfBook B s, bridgeOfBook B t; P] = min (s : ℝ) t - s * t) ∧
      IndepFun (fun ω t ↦ bridgeOfBook B t ω) (fun ω (_ : Unit) ↦ B 1 ω) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hG : IsGaussianProcess (Sum.elim (bridgeOfBook B) fun _ : Unit ↦ B 1) P := by
    classical
    refine hB.isGaussianProcess.of_isGaussianProcess fun s ↦ ?_
    rcases s with t | _
    · exact ⟨{unitToNNRealBook t, 1},
        { toFun x := x ⟨unitToNNRealBook t, by simp⟩ - (t : ℝ) * x ⟨1, by simp⟩
          map_add' x y := by simp only [Pi.add_apply]; ring
          map_smul' c x := by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
        fun _ ↦ rfl⟩
    · exact ⟨{1},
        { toFun x := x ⟨1, by simp⟩
          map_add' x y := by simp only [Pi.add_apply]
          map_smul' c x := by simp only [Pi.smul_apply, RingHom.id_apply] },
        fun _ ↦ rfl⟩
  have hm : ∀ u, MemLp (B u) 2 P := fun u ↦ (hB.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hm' : ∀ (c : ℝ) u, MemLp (fun ω ↦ c * B u ω) 2 P := fun c u ↦ (hm u).const_mul c
  have hX : ∀ s, bridgeOfBook B s = B (unitToNNRealBook s) - fun ω ↦ (s : ℝ) * B 1 ω :=
    fun _ ↦ rfl
  have hB' : ∀ a b : ℝ≥0, cov[B a, B b; P] = min (a : ℝ) b := fun a b ↦ by
    rw [hB.covariance_eval, NNReal.coe_min]
  refine ⟨hG.comp_right Sum.inl, fun t ↦ ?_, fun s t ↦ ?_, ?_⟩
  · change ∫ ω, B (unitToNNRealBook t) ω - (t : ℝ) * B 1 ω ∂P = 0
    rw [integral_sub (hB.integrable_eval _) ((hB.integrable_eval 1).const_mul _),
      integral_const_mul, hB.integral_eval, hB.integral_eval, mul_zero, sub_zero]
  · rw [hX, hX, covariance_sub_sub (hm _) (hm' _ _) (hm _) (hm' _ _),
      covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_left,
      covariance_const_mul_right]
    simp only [hB', coe_unitToNNRealBook, NNReal.coe_one, min_eq_left s.2.2,
      min_eq_right t.2.2, min_self]
    ring
  · refine hG.indepFun_of_covariance_eq_zero (fun t ↦ hG.aemeasurable (.inl t))
      (fun u ↦ hG.aemeasurable (.inr u)) fun s _ ↦ ?_
    rw [hX, covariance_sub_left (hm _) (hm' _ _) (hm 1), covariance_const_mul_left]
    simp only [hB', coe_unitToNNRealBook, NNReal.coe_one, min_eq_left s.2.2, min_self]
    ring

/-- The covariance `K_H(s, t) = (s^{2H} + t^{2H} - |s - t|^{2H}) / 2` of a fractional Brownian
motion. -/
noncomputable def fbmCovBook (H : ℝ) (s t : ℝ≥0) : ℝ :=
  ((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H) - |(s : ℝ) - t| ^ (2 * H)) / 2

/-- **Definition (fractional Brownian motion).** Let `0 < H < 1`. A fractional Brownian motion
with the Hurst index `H` is a centered Gaussian process `(X_t)_{t ≥ 0}` with the covariance
`K_H(s, t) = (s^{2H} + t^{2H} - |s - t|^{2H}) / 2`.

In Lean: `K_H` is `fbmCovBook H`, and the index set is `ℝ≥0`. -/
@[book "def:gpr-fbm"]
def IsFBMBook (H : ℝ) (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop :=
  0 < H ∧ H < 1 ∧ IsGaussianProcess X P ∧ (∀ t, P[X t] = 0) ∧
    ∀ s t, cov[X s, X t; P] = fbmCovBook H s t

/-- The covariance `((n+1)^{2H} - 2 n^{2H} + (n-1)^{2H}) / 2` of two increments of a
fractional Brownian motion. -/
noncomputable def fbmIncrBook (H n : ℝ) : ℝ :=
  ((n + 1) ^ (2 * H) - 2 * n ^ (2 * H) + (n - 1) ^ (2 * H)) / 2

theorem fbmIncrBook_pos {H n : ℝ} (hH : 1 / 2 < H) (hn : 1 ≤ n) : 0 < fbmIncrBook H n := by
  have h := (strictConvexOn_rpow (p := 2 * H) (by linarith)).2 (Set.mem_Ici.2 (by linarith))
    (Set.mem_Ici.2 (by linarith)) (fun h ↦ by linarith : n - 1 ≠ n + 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * (n - 1) + 1 / 2 * (n + 1) = n by ring] at h
  rw [fbmIncrBook]
  linarith

theorem fbmIncrBook_neg {H n : ℝ} (hH0 : 0 < H) (hH : H < 1 / 2) (hn : 1 ≤ n) :
    fbmIncrBook H n < 0 := by
  have h := (Real.strictConcaveOn_rpow (p := 2 * H) (by linarith) (by linarith)).2
    (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith))
    (fun h ↦ by linarith : n - 1 ≠ n + 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * (n - 1) + 1 / 2 * (n + 1) = n by ring] at h
  rw [fbmIncrBook]
  linarith

/-- **Proposition (fractional Brownian motion).** Let `0 < H < 1`. 1. `K_H` is a covariance
function on `[0, ∞)`, so a fractional Brownian motion `X` exists. 2. `X_0 = 0` almost surely,
and `X_t - X_s ∼ N(0, |t - s|^{2H})`. For each `s ≥ 0` the process `(X_{s+t} - X_s)_{t ≥ 0}`
has the same finite-dimensional distributions as `X`. So has `(c^{-H} X_{ct})_{t ≥ 0}` for each
`c > 0`. 3. For `H = 1/2`, `K_H(s, t) = min(s, t)`. For `n ≥ 1` the covariance of the
increments `X_1 - X_0` and `X_{n+1} - X_n` is `((n+1)^{2H} - 2 n^{2H} + (n-1)^{2H}) / 2`,
which is positive for `H > 1/2`, zero for `H = 1/2` and negative for `H < 1/2`.

In Lean: part 3. The sign is proved for each real `n ≥ 1`. This is partial: parts 1 and 2 are
not proved. -/
@[book "prop:gpr-fbm"]
theorem gpr_fbm_book :
    (∀ s t, fbmCovBook (1 / 2) s t = min (s : ℝ) t) ∧
    (∀ {H : ℝ} {X : ℝ≥0 → Ω → ℝ}, IsFBMBook H X P → ∀ n : ℕ, 1 ≤ n →
      cov[X 1 - X 0, X (n + 1) - X n; P] = fbmIncrBook H n) ∧
    ∀ {H n : ℝ}, 1 ≤ n → (1 / 2 < H → 0 < fbmIncrBook H n) ∧
      (H = 1 / 2 → fbmIncrBook H n = 0) ∧ (0 < H → H < 1 / 2 → fbmIncrBook H n < 0) := by
  refine ⟨fun s t ↦ ?_, fun {H} X hX n hn ↦ ?_, fun {H} n hn ↦
    ⟨fun hH ↦ fbmIncrBook_pos hH hn, fun hH ↦ ?_, fun hH0 hH ↦ fbmIncrBook_neg hH0 hH hn⟩⟩
  · simp only [fbmCovBook, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    rcases le_total (s : ℝ) t with h | h
    · rw [abs_of_nonpos (by linarith), min_eq_left h]
      ring
    · rw [abs_of_nonneg (by linarith), min_eq_right h]
      ring
  · obtain ⟨hH0, -, hG, -, hc⟩ := hX
    have := hG.isProbabilityMeasure
    have hm : ∀ u, MemLp (X u) 2 P := fun u ↦ (hG.hasGaussianLaw_eval u).memLp_two
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2H : 2 * H ≠ 0 := by positivity
    have e1 : |(1 : ℝ) - (n + 1)| = n := by
      rw [abs_sub_comm, add_sub_cancel_right, abs_of_nonneg (by positivity)]
    have e2 : |(1 : ℝ) - n| = n - 1 := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have e3 : |(0 : ℝ) - (n + 1)| = n + 1 := by
      rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have e4 : |(0 : ℝ) - n| = n := by rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    rw [covariance_sub_sub (hm 1) (hm 0) (hm _) (hm _)]
    simp only [hc, fbmCovBook, fbmIncrBook, NNReal.coe_one, NNReal.coe_zero, NNReal.coe_add,
      NNReal.coe_natCast, e1, e2, e3, e4, Real.one_rpow, Real.zero_rpow h2H]
    ring
  · subst hH
    simp only [fbmIncrBook, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    ring

end Bridge

section Regression

/-- The forward substitution: the solution `w` of `L w = c` for a lower triangular `L`, by
`w_i = (c_i - ∑_{k<i} L_{ik} w_k) / L_{ii}`. -/
noncomputable def forwardBook (L : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  (c i - ∑ k ∈ range i, if _hk : k < i then L i k * forwardBook L c k else 0) / L i i
termination_by i
decreasing_by omega

theorem forwardBook_spec (L : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (i : ℕ) (hL : L i i ≠ 0) :
    ∑ k ∈ range (i + 1), L i k * forwardBook L c k = c i := by
  have h : ∑ k ∈ range i, (if hk : k < i then L i k * forwardBook L c k else 0) =
      ∑ k ∈ range i, L i k * forwardBook L c k :=
    Finset.sum_congr rfl fun k hk ↦ by simp only [Finset.mem_range.1 hk, ↓reduceDIte]
  have e : forwardBook L c i = (c i - ∑ k ∈ range i, L i k * forwardBook L c k) / L i i := by
    rw [forwardBook, h]
  have h2 : L i i * ((c i - ∑ k ∈ range i, L i k * forwardBook L c k) / L i i) =
      c i - ∑ k ∈ range i, L i k * forwardBook L c k := by
    field_simp
  rw [Finset.sum_range_succ, e, h2]
  ring

/-- **Algorithm (mean and variance given noisy values).** One Cholesky factorization of `A`
costs about `n^3/6` multiplications. Then each mean costs `n` and each variance about `n^2/2`.
The code is for `m = 0`: with `c_i = k(s, t_i)`, the mean is `∑ c_i α_i`, where `A α = y`, and
the variance is `k(s, s) - ∑ w_i^2`, where `w` is the forward solution of `L w = c`.

In Lean: `posteriorBook k t n L α s` is the pair (mean, variance), and `forwardBook_spec`
shows that `w` solves `L w = c`. This is partial: that the pair is the conditional mean and
variance of `X_s` is not proved. -/
@[book "alg:gpr-posterior"]
noncomputable def posteriorBook (k : ℝ → ℝ → ℝ) (t : ℕ → ℝ) (n : ℕ) (L : ℕ → ℕ → ℝ)
    (α : ℕ → ℝ) (s : ℝ) : ℝ × ℝ :=
  (∑ i ∈ range n, k s (t i) * α i,
    k s s - ∑ i ∈ range n, forwardBook L (fun i ↦ k s (t i)) i ^ 2)

/-- Keep the pair with the smaller value. -/
noncomputable def keepMinBook {β : Type*} (b r : β × ℝ) : β × ℝ := if r.2 < b.2 then r else b

theorem foldl_keepMinBook {β : Type*} (l : List (β × ℝ)) (b : β × ℝ) :
    (l.foldl keepMinBook b = b ∨ l.foldl keepMinBook b ∈ l) ∧
      (l.foldl keepMinBook b).2 ≤ b.2 ∧ ∀ x ∈ l, (l.foldl keepMinBook b).2 ≤ x.2 := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (keepMinBook b a)
    have hk1 : keepMinBook b a = b ∨ keepMinBook b a = a := by
      unfold keepMinBook
      split_ifs <;> simp
    have hk2 : (keepMinBook b a).2 ≤ b.2 := by
      unfold keepMinBook
      split_ifs with h
      · exact h.le
      · exact le_rfl
    have hk3 : (keepMinBook b a).2 ≤ a.2 := by
      unfold keepMinBook
      split_ifs with h
      · exact le_rfl
      · exact not_lt.1 h
    refine ⟨?_, h2.trans hk2, fun x hx ↦ ?_⟩
    · rcases h1 with h | h
      · rcases hk1 with h' | h'
        · left
          rw [h, h']
        · right
          rw [h, h']
          exact List.mem_cons.2 (Or.inl rfl)
      · right
        exact List.mem_cons_of_mem _ h
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact h2.trans hk3
      · exact h3 x hx

/-- **Algorithm (fit the parameters by the likelihood).** The log likelihood can have several
local maxima, so the function searches from many starts. `Minimize` is a quasi-Newton descent
for `-l`, where `l` is the log likelihood. The best maximum found need not be the global one.

In Lean: `minimize u` is the pair (point, value) that the local search returns from the start
`u`, and the starts are `u0 :: us`. `fitBook_spec` shows that the result is one of the local
results, with the least value. -/
@[book "alg:gpr-fit"]
noncomputable def fitBook {β : Type*} (minimize : β → β × ℝ) (u0 : β) (us : List β) : β × ℝ :=
  ((u0 :: us).map minimize).foldl keepMinBook (minimize u0)

theorem fitBook_spec {β : Type*} (minimize : β → β × ℝ) (u0 : β) (us : List β) :
    fitBook minimize u0 us ∈ (u0 :: us).map minimize ∧
      ∀ u ∈ u0 :: us, (fitBook minimize u0 us).2 ≤ (minimize u).2 := by
  obtain ⟨h1, -, h3⟩ := foldl_keepMinBook ((u0 :: us).map minimize) (minimize u0)
  refine ⟨?_, fun u hu ↦ h3 _ (List.mem_map_of_mem hu)⟩
  rcases h1 with h | h
  · rw [fitBook, h]
    exact List.mem_map_of_mem (List.mem_cons.2 (Or.inl rfl))
  · exact h

end Regression

end Math3.P4
