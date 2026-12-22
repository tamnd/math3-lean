/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Math3.P2.Ch01DescriptiveStatistics

/-!
# P2 Chapter 2: sampling distributions

This module states and proves results of Chapter 2 of the volume P2.

* Statistics and their sampling distributions.
* The mean and the variance of the sample mean, and the sample variance is unbiased.
* Normal vectors as affine images of standard normal vectors, their affine images, and
  orthogonal invariance.
* The Helmert matrix.
* The `t` law and the `F` law as laws of quotients, and the law of `1 / F`.
* Slutsky's theorem for sums and products, from Mathlib.

Not stated here: the density of a normal vector, the independence of uncorrelated blocks,
the independence of orthogonal projections, the mgf of the chi-squared law, sums of
chi-squared variables, the law of the squared length of a projection, the laws of the mean
and the variance of a normal sample, the density of the `t` law and its limit, the studentized
mean of a normal sample, the density of the `F` law, the asymptotic normality of the
studentized mean, the delta method and the asymptotic law of the sample quantile.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P2

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

/-! ### Statistics -/

/-- Let `X_1, ..., X_n` be a sample. A **statistic** is a random variable
`T = g(X_1, ..., X_n)`, where `g` is a fixed function from `ℝ^n` to `ℝ^m` that does not depend
on unknown parameters.

In Lean: `sdistStatistic g X` is the random variable `ω ↦ g(X_1(ω), ..., X_n(ω))`. -/
@[book "def:sdist-statistic"]
def sdistStatistic {Ω : Type*} {n m : ℕ} (g : (Fin n → ℝ) → (Fin m → ℝ))
    (X : Fin n → Ω → ℝ) : Ω → (Fin m → ℝ) :=
  fun ω => g fun i => X i ω

/-- The **sampling distribution** of a statistic `T` is the law of `T` as a random variable:
the probabilities `P(T ∈ B)` for the sets `B` of values.

In Lean: the image measure of `P` under `T`. -/
@[book "def:sdist-sampling-distribution"]
noncomputable def sdistLaw {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (T : Ω → E) : Measure E :=
  P.map T

/-! ### The sample mean and the sample variance -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
  {X : Fin n → Ω → ℝ}

theorem sdist_mean_eq :
    (fun ω => descMean fun i => X i ω) = fun ω => (n : ℝ)⁻¹ * ∑ i, X i ω := by
  funext ω
  rw [descMean, div_eq_inv_mul]

theorem sdist_mean_memLp (hL2 : ∀ i, MemLp (X i) 2 P) :
    MemLp (fun ω => descMean fun i => X i ω) 2 P := by
  rw [sdist_mean_eq]
  exact (memLp_finsetSum univ fun i _ => hL2 i).const_mul _

/-- Let `X_1, ..., X_n` be i.i.d. with the mean `μ` and the variance `σ² < ∞`. Then
`E[X̄] = μ` and `Var(X̄) = σ²/n`.

In Lean: the first equation, for integrable `X_i` with the mean `μ`. -/
@[book "prop:sdist-mean-of-mean"]
theorem sdist_mean_of_mean (hn : 0 < n) {μ : ℝ} (hint : ∀ i, Integrable (X i) P)
    (hmean : ∀ i, P[X i] = μ) :
    P[fun ω => descMean fun i => X i ω] = μ := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [sdist_mean_eq, integral_const_mul, integral_finsetSum _ fun i _ => hint i]
  simp only [hmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]

/-- Let `X_1, ..., X_n` be i.i.d. with the mean `μ` and the variance `σ² < ∞`. Then
`E[X̄] = μ` and `Var(X̄) = σ²/n`.

In Lean: the second equation, for pairwise independent `X_i` in `L²` with the variance
`σ²`. -/
@[book "prop:sdist-mean-of-mean"]
theorem sdist_variance_of_mean (hn : 0 < n) {σ2 : ℝ} (hL2 : ∀ i, MemLp (X i) 2 P)
    (hind : Pairwise fun i j => IndepFun (X i) (X j) P) (hvar : ∀ i, variance (X i) P = σ2) :
    variance (fun ω => descMean fun i => X i ω) P = σ2 / n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have e : (fun ω => (n : ℝ)⁻¹ * ∑ i, X i ω) = fun ω => (n : ℝ)⁻¹ * (∑ i, X i) ω := by
    funext ω
    rw [Finset.sum_apply]
  rw [sdist_mean_eq, e, variance_const_mul,
    IndepFun.variance_sum (fun i _ => hL2 i) (fun i _ j _ hij => hind hij)]
  simp only [hvar, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Let `X_1, ..., X_n` be i.i.d. with the variance `σ² < ∞`, and let `n ≥ 2`. Then
`E[S²] = σ²`.

In Lean: for pairwise independent `X_i` in `L²` with one mean `μ` and the variance `σ²`. -/
@[book "prop:sdist-unbiased-s2"]
theorem sdist_unbiased_s2 (hn : 2 ≤ n) {μ σ2 : ℝ} (hL2 : ∀ i, MemLp (X i) 2 P)
    (hind : Pairwise fun i j => IndepFun (X i) (X j) P) (hmean : ∀ i, P[X i] = μ)
    (hvar : ∀ i, variance (X i) P = σ2) :
    P[fun ω => descSampleVar fun i => X i ω] = σ2 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set M : Ω → ℝ := fun ω => descMean fun i => X i ω
  have hM : MemLp M 2 P := sdist_mean_memLp hL2
  have hMmean : P[M] = μ :=
    sdist_mean_of_mean (by omega) (fun i => (hL2 i).integrable one_le_two) hmean
  have hMvar : variance M P = σ2 / n := sdist_variance_of_mean (by omega) hL2 hind hvar
  have h2 : ∀ i, ∫ ω, X i ω ^ 2 ∂P = σ2 + μ ^ 2 := by
    intro i
    have h := variance_eq_sub (hL2 i)
    have e : ∫ ω, X i ω ^ 2 ∂P = ∫ ω, (X i ^ 2) ω ∂P := rfl
    rw [hvar, hmean] at h
    linarith
  have hM2 : ∫ ω, M ω ^ 2 ∂P = σ2 / n + μ ^ 2 := by
    have h := variance_eq_sub hM
    have e : ∫ ω, M ω ^ 2 ∂P = ∫ ω, (M ^ 2) ω ∂P := rfl
    rw [hMvar, hMmean] at h
    linarith
  have hS : (fun ω => descSampleVar fun i => X i ω) =
      fun ω => (∑ i, X i ω ^ 2 - n * M ω ^ 2) / (n - 1) := by
    funext ω
    rw [descSampleVar, desc_variance_identity]
  rw [hS, integral_div, integral_sub (integrable_finsetSum _ fun i _ => (hL2 i).integrable_sq)
    (hM.integrable_sq.const_mul _), integral_finsetSum _ fun i _ => (hL2 i).integrable_sq,
    integral_const_mul, hM2]
  simp only [h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e1 : (n : ℝ) * (σ2 / n) = σ2 := by field_simp
  have key : (n : ℝ) * (σ2 + μ ^ 2) - n * (σ2 / n + μ ^ 2) = (n - 1) * σ2 := by
    linear_combination (-1 : ℝ) * e1
  rw [key, mul_div_cancel_left₀ σ2 hn1]

end Moments

/-! ### Normal vectors -/

/-- The law of a standard normal vector in `ℝ^k`: the product of `k` copies of `N(0, 1)`. -/
noncomputable def sdistStdNormal (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

section Normal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}

/-- A random vector `X` in `ℝ^p` has a **multivariate normal distribution** if `X = μ + A Z`
for a vector `μ` in `ℝ^p`, a `p × k` matrix `A` and a standard normal vector `Z` in `ℝ^k`.
With `Σ = A Aᵀ`, we write `X ∼ N_p(μ, Σ)`.

In Lean: `SdistIsMvn P X μ S` says that `X ∼ N_p(μ, S)` under `P`. -/
@[book "def:sdist-mvn"]
def SdistIsMvn (P : Measure Ω) (X : Ω → Fin p → ℝ) (μ : Fin p → ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∃ (k : ℕ) (A : Matrix (Fin p) (Fin k) ℝ) (Z : Ω → Fin k → ℝ),
    P.map Z = sdistStdNormal k ∧ S = A * A.transpose ∧ ∀ ω, X ω = μ + A.mulVec (Z ω)

/-- Let `X ∼ N_p(μ, Σ)`, let `B` be a `q × p` matrix and let `c` be a vector in `ℝ^q`. Then
`B X + c ∼ N_q(B μ + c, B Σ Bᵀ)`. In particular, each component `X_i` is `N(μ_i, Σ_ii)`, and
each combination `aᵀ X` is `N(aᵀ μ, aᵀ Σ a)`.

In Lean: the first sentence. The second sentence is not stated. -/
@[book "thm:sdist-mvn-affine"]
theorem sdist_mvn_affine {q : ℕ} {X : Ω → Fin p → ℝ} {μ : Fin p → ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} (h : SdistIsMvn P X μ S) (B : Matrix (Fin q) (Fin p) ℝ)
    (c : Fin q → ℝ) :
    SdistIsMvn P (fun ω => B.mulVec (X ω) + c) (B.mulVec μ + c) (B * S * B.transpose) := by
  obtain ⟨k, A, Z, hZ, hS, hX⟩ := h
  refine ⟨k, B * A, Z, hZ, ?_, fun ω => ?_⟩
  · rw [hS]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  · rw [hX ω, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    exact add_right_comm _ _ _

/-- Let `Z` be a standard normal vector in `ℝ^n` and let `Q` be an orthogonal `n × n` matrix.
Then `Q Z` is a standard normal vector. More generally, if `X ∼ N_n(μ, σ² I)`, then
`Q X ∼ N_n(Q μ, σ² I)`.

In Lean: the second sentence, for `Q Qᵀ = I`. The first sentence is the case `μ = 0`,
`σ² = 1`, in the sense of `SdistIsMvn`. -/
@[book "prop:sdist-orthogonal-invariance"]
theorem sdist_orthogonal_invariance {X : Ω → Fin p → ℝ} {μ : Fin p → ℝ} {σ2 : ℝ}
    (h : SdistIsMvn P X μ (σ2 • 1)) {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q * Q.transpose = 1) :
    SdistIsMvn P (fun ω => Q.mulVec (X ω)) (Q.mulVec μ) (σ2 • 1) := by
  obtain ⟨k, A, Z, hZ, hS, hX⟩ := h
  refine ⟨k, Q * A, Z, hZ, ?_, fun ω => ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A, ← hS, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hQ]
  · rw [hX ω, Matrix.mulVec_add, Matrix.mulVec_mulVec]

end Normal

/-- The **Helmert matrix** of order `n ≥ 2` is the `n × n` matrix `H` with the first row
`(1/√n)(1, 1, ..., 1)` and, for `k = 1, ..., n - 1`, the row `k + 1`
`h_{k+1}ᵀ = (1/√(k(k + 1)))(1, ..., 1, -k, 0, ..., 0)`, with `k` ones.

In Lean: the rows and the columns are indexed from `0`, so the row `k + 1` of the book is the
row `k`. -/
@[book "def:sdist-helmert-matrix"]
noncomputable def sdistHelmert (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if (i : ℕ) = 0 then 1 / √n
  else if (j : ℕ) < i then 1 / √((i : ℝ) * (i + 1))
  else if (j : ℕ) = i then -(i : ℝ) / √((i : ℝ) * (i + 1))
  else 0

/-! ### The chi-squared, `t` and `F` laws -/

/-- The chi-squared law with `k` degrees of freedom: the law of `Z_1² + ... + Z_k²` for a
standard normal vector `Z` in `ℝ^k`. -/
noncomputable def sdistChiSq (k : ℕ) : Measure ℝ :=
  (sdistStdNormal k).map fun z => ∑ i, z i ^ 2

instance (k : ℕ) : IsProbabilityMeasure (sdistStdNormal k) := by
  unfold sdistStdNormal
  infer_instance

instance (k : ℕ) : IsProbabilityMeasure (sdistChiSq k) := by
  unfold sdistChiSq
  exact isProbabilityMeasure_map
    (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2).aemeasurable

/-- Let `Z` and `V` be independent, with `Z ∼ N(0, 1)` and `V ∼ χ²(k)`. The law of
`T = Z / √(V / k)` is the **t distribution** with `k` degrees of freedom, also called
Student's `t` law. We write `T ∼ t(k)`.

In Lean: the image of the product law of `Z` and `V` under `(z, v) ↦ z / √(v / k)`. -/
@[book "def:sdist-t"]
noncomputable def sdistT (k : ℕ) : Measure ℝ :=
  ((gaussianReal 0 1).prod (sdistChiSq k)).map fun x => x.1 / √(x.2 / k)

/-- Let `U` and `V` be independent, with `U ∼ χ²(m)` and `V ∼ χ²(n)`. The law of
`F = (U / m) / (V / n)` is the **F distribution** with `m` and `n` degrees of freedom. We
write `F ∼ F(m, n)`, and `F_{m,n,α}` for its upper point, with `P(F > F_{m,n,α}) = α`.

In Lean: the image of the product law of `U` and `V` under `(u, v) ↦ (u / m) / (v / n)`. The
upper point is not defined here. -/
@[book "def:sdist-f"]
noncomputable def sdistF (m n : ℕ) : Measure ℝ :=
  ((sdistChiSq m).prod (sdistChiSq n)).map fun x => x.1 / m / (x.2 / n)

/-- 1. If `T ∼ t(k)`, then `T² ∼ F(1, k)`.
2. If `F ∼ F(m, n)`, then `1/F ∼ F(n, m)`.

So `F_{1,k,α} = t_{k,α/2}²` and `F_{m,n,1-α} = 1/F_{n,m,α}`.

In Lean: part 2, as an equation of laws. Part 1 and the last sentence are not stated. -/
@[book "prop:sdist-t-squared-f"]
theorem sdist_f_inv (m n : ℕ) : (sdistF m n).map (fun x => 1 / x) = sdistF n m := by
  unfold sdistF
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.prod_swap (μ := sdistChiSq m) (ν := sdistChiSq n),
    Measure.map_map (by fun_prop) measurable_swap]
  congr 1
  funext x
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, one_div_div]

/-! ### Slutsky's theorem -/

/-- Let `X_n → X` in distribution and `Y_n → c` in probability, where `c` is a constant. Then

1. `X_n + Y_n → X + c` in distribution;
2. `Y_n X_n → c X` in distribution;
3. `X_n / Y_n → X / c` in distribution if `c ≠ 0`.

In Lean: parts 1 and 2, from Mathlib. Part 3 is not stated. -/
@[book "thm:sdist-slutsky"]
theorem sdist_slutsky {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X Y : ℕ → Ω → ℝ}
    {Z : Ω' → ℝ} {c : ℝ} (hXZ : TendstoInDistribution X atTop Z (fun _ => P) P')
    (hY : TendstoInMeasure P Y atTop fun _ => c) (hYm : ∀ n, AEMeasurable (Y n) P) :
    TendstoInDistribution (fun n ω => X n ω + Y n ω) atTop (fun ω => Z ω + c) (fun _ => P) P' ∧
      TendstoInDistribution (fun n ω => Y n ω * X n ω) atTop (fun ω => c * Z ω)
        (fun _ => P) P' :=
  ⟨hXZ.add_of_tendstoInMeasure_const hY hYm,
    hXZ.continuous_comp_prodMk_of_tendstoInMeasure_const (g := fun x : ℝ × ℝ => x.2 * x.1)
      (by fun_prop) hY hYm⟩

end Math3.P2
