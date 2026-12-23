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
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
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
* The independence of uncorrelated blocks of a normal vector and of orthogonal projections.
* Sums of chi-squared variables, the mean, the variance and the mgf of the chi-squared law, and
  the law of the squared length of a projection.
* The laws of the mean and the variance of a normal sample, and the studentized mean.
* The delta method, the asymptotic normality of the studentized mean and the limit of the `t` law.

Not stated here: the density of a normal vector, the densities of the `t` law and the `F` law, and
the asymptotic law of the sample quantile.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P2

noncomputable section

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
def sdistLaw {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (T : Ω → E) : Measure E :=
  P.map T

/-! ### The sample mean and the sample variance -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}

omit [MeasurableSpace Ω] in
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
theorem sdist_unbiased_s2 [IsProbabilityMeasure P] (hn : 2 ≤ n) {μ σ2 : ℝ}
    (hL2 : ∀ i, MemLp (X i) 2 P)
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
def sdistStdNormal (k : ℕ) : Measure (Fin k → ℝ) :=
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

In Lean: the first sentence.

Partial: The special cases of one component `X_i` and of one combination `aᵀX` are left out. -/
@[book "thm:sdist-mvn-affine"]
theorem sdist_mvn_affine {q : ℕ} {X : Ω → Fin p → ℝ} {μ : Fin p → ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} (h : SdistIsMvn P X μ S) (B : Matrix (Fin q) (Fin p) ℝ)
    (c : Fin q → ℝ) :
    SdistIsMvn P (fun ω => B.mulVec (X ω) + c) (B.mulVec μ + c) (B * S * B.transpose) := by
  obtain ⟨k, A, Z, hZ, hS, hX⟩ := h
  refine ⟨k, B * A, Z, hZ, ?_, fun ω => ?_⟩
  · rw [hS]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  · beta_reduce
    rw [hX ω, Matrix.mulVec_add, Matrix.mulVec_mulVec]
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
  · beta_reduce
    rw [hX ω, Matrix.mulVec_add, Matrix.mulVec_mulVec]

end Normal

/-- The **Helmert matrix** of order `n ≥ 2` is the `n × n` matrix `H` with the first row
`(1/√n)(1, 1, ..., 1)` and, for `k = 1, ..., n - 1`, the row `k + 1`
`h_{k+1}ᵀ = (1/√(k(k + 1)))(1, ..., 1, -k, 0, ..., 0)`, with `k` ones.

In Lean: the rows and the columns are indexed from `0`, so the row `k + 1` of the book is the
row `k`. -/
@[book "def:sdist-helmert-matrix"]
def sdistHelmert (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if (i : ℕ) = 0 then 1 / √n
  else if (j : ℕ) < i then 1 / √((i : ℝ) * (i + 1))
  else if (j : ℕ) = i then -(i : ℝ) / √((i : ℝ) * (i + 1))
  else 0

/-! ### The chi-squared, `t` and `F` laws -/

/-- The chi-squared law with `k` degrees of freedom: the law of `Z_1² + ... + Z_k²` for a
standard normal vector `Z` in `ℝ^k`. -/
def sdistChiSq (k : ℕ) : Measure ℝ :=
  (sdistStdNormal k).map fun z => ∑ i, z i ^ 2

instance (k : ℕ) : IsProbabilityMeasure (sdistStdNormal k) := by
  unfold sdistStdNormal
  infer_instance

instance (k : ℕ) : IsProbabilityMeasure (sdistChiSq k) := by
  unfold sdistChiSq
  infer_instance

/-- Let `Z` and `V` be independent, with `Z ∼ N(0, 1)` and `V ∼ χ²(k)`. The law of
`T = Z / √(V / k)` is the **t distribution** with `k` degrees of freedom, also called
Student's `t` law. We write `T ∼ t(k)`.

In Lean: the image of the product law of `Z` and `V` under `(z, v) ↦ z / √(v / k)`. -/
@[book "def:sdist-t"]
def sdistT (k : ℕ) : Measure ℝ :=
  ((gaussianReal 0 1).prod (sdistChiSq k)).map fun x => x.1 / √(x.2 / k)

/-- Let `U` and `V` be independent, with `U ∼ χ²(m)` and `V ∼ χ²(n)`. The law of
`F = (U / m) / (V / n)` is the **F distribution** with `m` and `n` degrees of freedom. We
write `F ∼ F(m, n)`, and `F_{m,n,α}` for its upper point, with `P(F > F_{m,n,α}) = α`.

In Lean: the image of the product law of `U` and `V` under `(u, v) ↦ (u / m) / (v / n)`.

Partial: The upper point `F_{m,n,α}` is left out. -/
@[book "def:sdist-f"]
def sdistF (m n : ℕ) : Measure ℝ :=
  ((sdistChiSq m).prod (sdistChiSq n)).map fun x => x.1 / m / (x.2 / n)

/-- 1. If `T ∼ t(k)`, then `T² ∼ F(1, k)`.
2. If `F ∼ F(m, n)`, then `1/F ∼ F(n, m)`.

So `F_{1,k,α} = t_{k,α/2}²` and `F_{m,n,1-α} = 1/F_{n,m,α}`.

In Lean: part 2, as an equation of laws. Part 1 and the equation for `t_{k,α/2}²` are in
`sdist_t_sq`. -/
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

In Lean: parts 1 and 2, from Mathlib.

Partial: Part 3, that `X_n / Y_n` tends to `X / c` in law when `c ≠ 0`, is left out. -/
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

section

open scoped NNReal

/-! ### Linear images of a standard normal vector -/

section Standard

open Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι κ κ' : Type*} [Fintype ι]
  {Z : Ω → ι → ℝ}

/-- The random vector `Z`, with the components `Z_i` for `i` in a finite type, is standard
normal under `P`. -/
structure SdistStd (P : Measure Ω) (Z : Ω → ι → ℝ) : Prop where
  aemeas : AEMeasurable Z P
  law : P.map Z = Measure.pi fun _ : ι => gaussianReal 0 1

/-- A random vector with the law of a standard normal vector is measurable up to a null set. -/
theorem sdist_std_of_map {k : ℕ} {Z : Ω → Fin k → ℝ} (h : P.map Z = sdistStdNormal k) :
    SdistStd P Z := by
  refine ⟨?_, h⟩
  by_contra hf
  have hP : P ≠ 0 := by
    rintro rfl
    have h1 := congrArg (fun m : Measure (Fin k → ℝ) => m Set.univ) h
    simp at h1
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  rw [Measure.map_of_not_aemeasurable_of_ne_zero hf hP] at h
  cases k with
  | zero => exact hf (measurable_of_subsingleton_codomain Z).aemeasurable
  | succ k =>
    have h1 := congrArg (fun m : Measure (Fin (k + 1) → ℝ) => m {Classical.ofNonempty}) h
    simp [sdistStdNormal] at h1

namespace SdistStd

theorem prob (h : SdistStd P Z) : IsProbabilityMeasure P := by
  have : IsProbabilityMeasure (P.map Z) := by
    rw [h.law]
    infer_instance
  exact P.isProbabilityMeasure_of_map h.aemeas

theorem aemeas_eval (h : SdistStd P Z) (i : ι) : AEMeasurable (fun ω => Z ω i) P :=
  (measurable_pi_apply i).comp_aemeasurable h.aemeas

theorem eval_law (h : SdistStd P Z) (i : ι) : P.map (fun ω => Z ω i) = gaussianReal 0 1 := by
  classical
  have h1 := AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable h.aemeas
  rw [h.law] at h1
  refine h1.symm.trans ?_
  have h2 := Measure.pi_map_eval (μ := fun _ : ι => gaussianReal 0 1) i
  simpa using h2

theorem iIndep (h : SdistStd P Z) : iIndepFun (fun i ω => Z ω i) P := by
  have := h.prob
  rw [iIndepFun_iff_map_fun_eq_pi_map h.aemeas_eval]
  simp only [h.eval_law]
  exact h.law

theorem gauss (h : SdistStd P Z) : HasGaussianLaw Z P := by
  have := h.prob
  refine h.iIndep.hasGaussianLaw fun i => ?_
  exact { aemeasurable := h.aemeas_eval i
          isGaussian_map := by
            rw [h.eval_law]
            infer_instance }

theorem memLp_eval (h : SdistStd P Z) (i : ι) : MemLp (fun ω => Z ω i) 2 P :=
  (h.gauss.eval i).memLp_two

theorem mean_eval (h : SdistStd P Z) (i : ι) : ∫ ω, Z ω i ∂P = 0 :=
  (HasLaw.integral_eq ⟨h.aemeas_eval i, h.eval_law i⟩).trans integral_id_gaussianReal

theorem cov_eval [DecidableEq ι] (h : SdistStd P Z) (i j : ι) :
    cov[fun ω => Z ω i, fun ω => Z ω j; P] = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    rw [covariance_self (h.aemeas_eval i),
      HasLaw.variance_eq ⟨h.aemeas_eval i, h.eval_law i⟩, variance_id_gaussianReal]
    rfl
  · exact (h.iIndep.indepFun hij).covariance_eq_zero (h.memLp_eval i) (h.memLp_eval j)

/-- `Cov((BZ)_i, (CZ)_j) = (B Cᵀ)_ij`. -/
theorem mulVec_cov (h : SdistStd P Z) (B : Matrix κ ι ℝ) (C : Matrix κ' ι ℝ) (i : κ) (j : κ') :
    cov[fun ω => (B *ᵥ Z ω) i, fun ω => (C *ᵥ Z ω) j; P] = (B * Cᵀ) i j := by
  classical
  have := h.prob
  simp only [mulVec, dotProduct]
  rw [covariance_fun_sum_fun_sum (fun k => (h.memLp_eval k).const_mul _)
    (fun k => (h.memLp_eval k).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, h.cov_eval,
    Matrix.mul_apply, transpose_apply]
  simp [mul_comm]

theorem mulVec_gauss [Finite κ] (h : SdistStd P Z) (B : Matrix κ ι ℝ) :
    HasGaussianLaw (fun ω => B *ᵥ Z ω) P :=
  have := Fintype.ofFinite κ
  h.gauss.map_fun (LinearMap.toContinuousLinearMap B.mulVecLin)

/-- If `B Cᵀ = 0`, then `B Z` and `C Z` are independent. -/
theorem indep [Finite κ] [Finite κ'] (h : SdistStd P Z) {B : Matrix κ ι ℝ}
    {C : Matrix κ' ι ℝ} (hBC : B * Cᵀ = 0) :
    IndepFun (fun ω => B *ᵥ Z ω) (fun ω => C *ᵥ Z ω) P :=
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  HasGaussianLaw.indepFun_of_covariance_eval (X := fun i ω => (B *ᵥ Z ω) i)
    (Y := fun j ω => (C *ᵥ Z ω) j)
    (h.gauss.map_fun ((LinearMap.toContinuousLinearMap B.mulVecLin).prod
      (LinearMap.toContinuousLinearMap C.mulVecLin)))
    fun i j => by
      rw [h.mulVec_cov, hBC]
      rfl

/-- If `B_s B_tᵀ = 0` for `s ≠ t`, then the vectors `B_t Z` are independent. -/
theorem iIndep_mulVec {τ : Type*} [Finite τ] {θ : τ → Type*} [∀ t, Finite (θ t)]
    (h : SdistStd P Z) (B : ∀ t, Matrix (θ t) ι ℝ) (hB : ∀ s t, s ≠ t → B s * (B t)ᵀ = 0) :
    iIndepFun (fun t ω => B t *ᵥ Z ω) P :=
  have := Fintype.ofFinite τ
  have := fun t => Fintype.ofFinite (θ t)
  HasGaussianLaw.iIndepFun_of_covariance_eval (X := fun t k ω => (B t *ᵥ Z ω) k)
    (h.gauss.map_fun (ContinuousLinearMap.pi fun t =>
      LinearMap.toContinuousLinearMap (B t).mulVecLin))
    fun s t hst i j => by
      rw [h.mulVec_cov, hB s t hst]
      rfl

theorem dot_gauss (h : SdistStd P Z) (a : ι → ℝ) : HasGaussianLaw (fun ω => a ⬝ᵥ Z ω) P :=
  (h.mulVec_gauss (Matrix.of fun _ : Fin 1 => a)).eval 0

/-- `aᵀ Z ∼ N(0, aᵀa)`. -/
theorem dot_law (h : SdistStd P Z) (a : ι → ℝ) :
    P.map (fun ω => a ⬝ᵥ Z ω) = gaussianReal 0 (a ⬝ᵥ a).toNNReal := by
  have hg := h.dot_gauss a
  have hv : Var[fun ω => a ⬝ᵥ Z ω; P] = a ⬝ᵥ a := by
    rw [← covariance_self hg.aemeasurable]
    exact h.mulVec_cov (Matrix.of fun _ : Fin 1 => a) (Matrix.of fun _ : Fin 1 => a) 0 0
  have hm : ∫ ω, a ⬝ᵥ Z ω ∂P = 0 := by
    have := h.prob
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ =>
      ((h.memLp_eval i).integrable one_le_two).const_mul (a i)]
    simp only [integral_const_mul, h.mean_eval, mul_zero, sum_const_zero]
  rw [hg.map_eq_gaussianReal, hv, hm]

/-- If the rows of `V` are orthonormal, then `V Z` is standard normal. -/
theorem orth [Fintype κ] [DecidableEq κ] (h : SdistStd P Z) {V : Matrix κ ι ℝ} (hV : V * Vᵀ = 1) :
    SdistStd P (fun ω => V *ᵥ Z ω) where
  aemeas := (h.mulVec_gauss V).aemeasurable
  law := by
    have := h.prob
    have hi : iIndepFun (fun k ω => (V *ᵥ Z ω) k) P :=
      HasGaussianLaw.iIndepFun_of_covariance_eq_zero (X := fun k ω => (V *ᵥ Z ω) k)
        (h.mulVec_gauss V) fun i j hij => by rw [h.mulVec_cov, hV, one_apply_ne hij]
    have hl : ∀ k, P.map (fun ω => (V *ᵥ Z ω) k) = gaussianReal 0 1 := fun k => by
      refine (h.dot_law (V k)).trans ?_
      have h1 : V k ⬝ᵥ V k = 1 := by
        have h2 := congrFun (congrFun hV k) k
        rwa [one_apply_eq] at h2
      rw [h1, Real.toNNReal_one]
    rw [iIndepFun_iff_map_fun_eq_pi_map fun k => ((h.mulVec_gauss V).eval k).aemeasurable] at hi
    simp only [hl] at hi
    exact hi

end SdistStd

/-! ### Projection matrices -/

/-- The spectral theorem for a real symmetric matrix, in terms of matrices. -/
theorem sdist_spectral [DecidableEq ι] {A : Matrix ι ι ℝ} (hs : Aᵀ = A) :
    ∃ (U : Matrix ι ι ℝ) (d : ι → ℝ), Uᵀ * U = 1 ∧ A = U * diagonal d * Uᵀ ∧
      A.trace = ∑ i, d i ∧ A.rank = #(univ.filter fun i => d i ≠ 0) := by
  classical
  have hA : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hs
  refine ⟨hA.eigenvectorUnitary, hA.eigenvalues, ?_, ?_, ?_, ?_⟩
  · have h1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h1
  · have h1 := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h1
    exact h1
  · exact hA.trace_eq_sum_eigenvalues
  · rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]

/-- The eigenvalues of a projection matrix are 0 and 1. -/
theorem sdist_proj_spectral [DecidableEq ι] {A : Matrix ι ι ℝ} (hs : Aᵀ = A) (hi : A * A = A) :
    ∃ (U : Matrix ι ι ℝ) (d : ι → ℝ), Uᵀ * U = 1 ∧ A = U * diagonal d * Uᵀ ∧
      A.trace = ∑ i, d i ∧ A.rank = #(univ.filter fun i => d i ≠ 0) ∧
      ∀ i, d i = 0 ∨ d i = 1 := by
  obtain ⟨U, d, h1, h2, h3, h4⟩ := sdist_spectral hs
  refine ⟨U, d, h1, h2, h3, h4, fun i => ?_⟩
  have hd : diagonal d = Uᵀ * A * U := by
    calc diagonal d = (Uᵀ * U) * diagonal d * (Uᵀ * U) := by
          rw [h1, Matrix.one_mul, Matrix.mul_one]
      _ = Uᵀ * (U * diagonal d * Uᵀ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * A * U := by rw [← h2]
  have hdd : diagonal d * diagonal d = diagonal d := by
    have h5 : U * Uᵀ = 1 := mul_eq_one_comm.1 h1
    rw [hd]
    calc Uᵀ * A * U * (Uᵀ * A * U) = Uᵀ * A * (U * Uᵀ) * A * U := by
          simp only [Matrix.mul_assoc]
      _ = Uᵀ * (A * A) * U := by
          rw [h5, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Uᵀ * A * U := by rw [hi]
  have h6 := congrFun (congrFun hdd i) i
  rw [diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at h6
  have h7 : d i * (d i - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h7 with h8 | h8
  · exact Or.inl h8
  · exact Or.inr (by linarith)

/-- The rank of a projection matrix is its trace. -/
theorem sdist_proj_trace {A : Matrix ι ι ℝ} (hs : Aᵀ = A) (hi : A * A = A) :
    A.trace = A.rank := by
  classical
  obtain ⟨U, d, -, -, h3, h4, h5⟩ := sdist_proj_spectral hs hi
  rw [h3, h4, ← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  rcases h5 i with h | h <;> simp [h]

/-- A projection matrix `A` of trace `r` is `VᵀV` for a matrix `V` with `r` orthonormal rows. -/
theorem sdist_proj_half {A : Matrix ι ι ℝ} (hs : Aᵀ = A) (hi : A * A = A) {r : ℕ}
    (ht : A.trace = r) : ∃ V : Matrix (Fin r) ι ℝ, V * Vᵀ = 1 ∧ Vᵀ * V = A := by
  classical
  obtain ⟨U, d, h1, h2, h3, -, h5⟩ := sdist_proj_spectral hs hi
  have hc : Fintype.card {i // d i = 1} = r := by
    have e : ∑ i, d i = ∑ i, if d i = 1 then (1 : ℝ) else 0 :=
      sum_congr rfl fun i _ => by rcases h5 i with h | h <;> simp [h]
    rw [ht, e, sum_boole, ← Fintype.card_subtype] at h3
    exact_mod_cast h3.symm
  let e : Fin r ≃ {i // d i = 1} := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨Uᵀ.submatrix (fun j => (e j : ι)) id, ?_, ?_⟩
  · ext j k
    have h6 := congrFun (congrFun h1 (e j)) (e k)
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id] at h6 ⊢
    rw [h6, Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.coe_inj, e.injective.eq_iff]
  · ext i k
    refine Eq.trans ?_ (congrFun (congrFun h2 i) k).symm
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id]
    rw [Equiv.sum_comp e fun s : {i // d i = 1} => U i s * U k s]
    have h7 : ∀ j, (∑ x, U i x * diagonal d x j) * U k j =
        if d j = 1 then U i j * U k j else 0 := by
      intro j
      rw [← Matrix.mul_apply, mul_diagonal]
      rcases h5 j with h | h <;> simp [h]
    simp only [h7]
    rw [← sum_filter]
    exact (sum_subtype _ (by simp) fun j => U i j * U k j).symm

theorem sdist_quad_eq {A : Matrix ι ι ℝ} (hs : Aᵀ = A) (hi : A * A = A) (z : ι → ℝ) :
    z ⬝ᵥ (A *ᵥ z) = (A *ᵥ z) ⬝ᵥ (A *ᵥ z) := by
  conv_lhs => rw [← hi, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hs]

namespace SdistStd

/-- For a projection matrix `A` of trace `r`, the law of `Zᵀ A Z` is `χ²(r)`. -/
theorem quad_law (h : SdistStd P Z) {A : Matrix ι ι ℝ} (hs : Aᵀ = A) (hi : A * A = A) {r : ℕ}
    (ht : A.trace = r) : P.map (fun ω => Z ω ⬝ᵥ (A *ᵥ Z ω)) = sdistChiSq r := by
  obtain ⟨V, h1, h2⟩ := sdist_proj_half hs hi ht
  have hq : ∀ z : ι → ℝ, z ⬝ᵥ (A *ᵥ z) = ∑ j, (V *ᵥ z) j ^ 2 := by
    intro z
    rw [← h2, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact sum_congr rfl fun j _ => (sq _).symm
  have h3 := h.orth h1
  have h4 : Measurable fun z : Fin r → ℝ => ∑ i, z i ^ 2 := by fun_prop
  rw [sdistChiSq, sdistStdNormal, ← h3.law,
    AEMeasurable.map_map_of_aemeasurable h4.aemeasurable h3.aemeas]
  simp only [hq]
  rfl

theorem quad_aemeas (h : SdistStd P Z) (A : Matrix ι ι ℝ) :
    AEMeasurable (fun ω => Z ω ⬝ᵥ (A *ᵥ Z ω)) P := by
  have h1 : Measurable fun z : ι → ℝ => z ⬝ᵥ (A *ᵥ z) := by
    simp only [dotProduct, mulVec]
    fun_prop
  exact h1.comp_aemeasurable h.aemeas

/-- `aᵀ Z` and `Zᵀ A Z` are independent if `A a = 0`. -/
theorem indep_dot_quad (h : SdistStd P Z) {A : Matrix ι ι ℝ} (hs : Aᵀ = A) (hi : A * A = A)
    {a : ι → ℝ} (h0 : A *ᵥ a = 0) :
    IndepFun (fun ω => a ⬝ᵥ Z ω) (fun ω => Z ω ⬝ᵥ (A *ᵥ Z ω)) P := by
  have h1 : (Matrix.of fun _ : Fin 1 => a) * Aᵀ = 0 := by
    ext i j
    have h2 := congrFun h0 j
    rw [mulVec, dotProduct_comm] at h2
    exact h2
  have hφ : Measurable fun v : Fin 1 → ℝ => v 0 := measurable_pi_apply 0
  have hψ : Measurable fun w : ι → ℝ => w ⬝ᵥ w := by
    simp only [dotProduct]
    fun_prop
  have h3 := (h.indep h1).comp hφ hψ
  simp only [sdist_quad_eq hs hi]
  exact h3

/-- The quadratic forms of two projection matrices with `A B = 0` are independent. -/
theorem indep_quad_quad (h : SdistStd P Z) {A B : Matrix ι ι ℝ} (hsA : Aᵀ = A) (hiA : A * A = A)
    (hsB : Bᵀ = B) (hiB : B * B = B) (hAB : A * B = 0) :
    IndepFun (fun ω => Z ω ⬝ᵥ (A *ᵥ Z ω)) (fun ω => Z ω ⬝ᵥ (B *ᵥ Z ω)) P := by
  have h1 : A * Bᵀ = 0 := by rw [hsB, hAB]
  have hm : Measurable fun w : ι → ℝ => w ⬝ᵥ w := by
    simp only [dotProduct]
    fun_prop
  simp only [sdist_quad_eq hsA hiA, sdist_quad_eq hsB hiB]
  exact (h.indep h1).comp hm hm

/-- If `A` is a projection matrix of trace `r` and `A c = 0` with `cᵀc = s² > 0`, then the law of
`(cᵀZ / s) / √(ZᵀAZ / r)` is `t(r)`. -/
theorem t_law (h : SdistStd P Z) {A : Matrix ι ι ℝ} (hs : Aᵀ = A) (hi : A * A = A) {r : ℕ}
    (ht : A.trace = r) {c : ι → ℝ} (h0 : A *ᵥ c = 0) {s : ℝ} (hs0 : 0 < s)
    (hc : c ⬝ᵥ c = s ^ 2) :
    P.map (fun ω => c ⬝ᵥ Z ω / s / √(Z ω ⬝ᵥ (A *ᵥ Z ω) / r)) = sdistT r := by
  have := h.prob
  have h1 : A *ᵥ (s⁻¹ • c) = 0 := by rw [mulVec_smul, h0, smul_zero]
  have h2 : (s⁻¹ • c) ⬝ᵥ (s⁻¹ • c) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, hc, smul_eq_mul, smul_eq_mul]
    field_simp
  have h3 := h.dot_law (s⁻¹ • c)
  rw [h2, Real.toNNReal_one] at h3
  have h4 := (h.dot_gauss (s⁻¹ • c)).aemeasurable
  have h5 := (indepFun_iff_map_prod_eq_prod_map_map h4 (h.quad_aemeas A)).1
    (h.indep_dot_quad hs hi h1)
  have h6 : Measurable fun x : ℝ × ℝ => x.1 / √(x.2 / r) := by fun_prop
  rw [sdistT, ← h3, ← h.quad_law hs hi ht, ← h5,
    AEMeasurable.map_map_of_aemeasurable h6.aemeasurable (h4.prodMk (h.quad_aemeas A))]
  congr 1
  funext ω
  simp only [Function.comp_apply, smul_dotProduct, smul_eq_mul]
  rw [div_eq_inv_mul (c ⬝ᵥ Z ω) s]

/-- If `A` and `B` are projection matrices of traces `m` and `n` with `A B = 0`, then the law of
`(ZᵀAZ / m) / (ZᵀBZ / n)` is `F(m, n)`. -/
theorem f_law (h : SdistStd P Z) {A B : Matrix ι ι ℝ} (hsA : Aᵀ = A) (hiA : A * A = A)
    (hsB : Bᵀ = B) (hiB : B * B = B) (hAB : A * B = 0) {m n : ℕ} (hm : A.trace = m)
    (hn : B.trace = n) :
    P.map (fun ω => Z ω ⬝ᵥ (A *ᵥ Z ω) / m / (Z ω ⬝ᵥ (B *ᵥ Z ω) / n)) = sdistF m n := by
  have := h.prob
  have h5 := (indepFun_iff_map_prod_eq_prod_map_map (h.quad_aemeas A) (h.quad_aemeas B)).1
    (h.indep_quad_quad hsA hiA hsB hiB hAB)
  have h6 : Measurable fun x : ℝ × ℝ => x.1 / m / (x.2 / n) := by fun_prop
  rw [sdistF, ← h.quad_law hsA hiA hm, ← h.quad_law hsB hiB hn, ← h5,
    AEMeasurable.map_map_of_aemeasurable h6.aemeasurable
      ((h.quad_aemeas A).prodMk (h.quad_aemeas B))]
  rfl

end SdistStd

/-- A variable with a normal law of positive variance is measurable up to a null set. -/
theorem sdist_aemeas_of_law {f : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (h : P.map f = gaussianReal m v) : AEMeasurable f P := by
  by_contra hf
  have hP : P ≠ 0 := by
    rintro rfl
    have h1 := congrArg (fun m : Measure ℝ => m Set.univ) h
    simp at h1
  have : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  rw [Measure.map_of_not_aemeasurable_of_ne_zero hf hP] at h
  have h1 := congrArg (fun m : Measure ℝ => m {Classical.ofNonempty}) h
  simp at h1

/-- Independent variables with the laws `N(m_i, σ²)` are `m_i + σ Z_i` for a standard normal
vector `Z`. -/
theorem sdist_std_of_iIndep {Y : ι → Ω → ℝ} (hY : iIndepFun Y P)
    (hm : ∀ i, AEMeasurable (Y i) P) {m : ι → ℝ} {σ : ℝ≥0} (hσ : σ ≠ 0)
    (hl : ∀ i, P.map (Y i) = gaussianReal (m i) (σ ^ 2)) :
    SdistStd P (fun ω i => (Y i ω - m i) / σ) := by
  have := hY.isProbabilityMeasure
  have hg : ∀ i, Measurable fun x : ℝ => (x - m i) / σ := fun i => by fun_prop
  have h1 := hY.comp (fun i x => (x - m i) / σ) hg
  have h2 : ∀ i, AEMeasurable (fun ω => (Y i ω - m i) / σ) P := fun i =>
    (hg i).comp_aemeasurable (hm i)
  refine ⟨aemeasurable_pi_iff.2 h2, ?_⟩
  have h3 := (iIndepFun_iff_map_fun_eq_pi_map h2).1 h1
  refine h3.trans (congrArg Measure.pi (funext fun i => ?_))
  have h4 : P.map (fun ω => (Y i ω - m i) / σ) = (P.map (Y i)).map fun x => (x - m i) / σ :=
    (AEMeasurable.map_map_of_aemeasurable (hg i).aemeasurable (hm i)).symm
  have h5 : (fun x : ℝ => (x - m i) / σ) = (fun x => x / (σ : ℝ)) ∘ fun x => x - m i := rfl
  refine h4.trans ?_
  rw [hl, h5, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const,
    gaussianReal_map_div_const, sub_self, zero_div]
  congr 1
  have h6 : (σ : ℝ≥0) ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have h7 : (NNReal.mk ((σ : ℝ) ^ 2) (sq_nonneg _)) = σ ^ 2 := by
    ext
    simp
  rw [h7, div_self h6]

end Standard

section NormalTheory

open Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The covariances of the components of `X ∼ N_p(μ, Σ)` are the entries of `Σ`. -/
theorem sdist_mvn_cov {p : ℕ} {X : Ω → Fin p → ℝ} {μ : Fin p → ℝ} {S : Matrix (Fin p) (Fin p) ℝ}
    (h : SdistIsMvn P X μ S) (i j : Fin p) :
    cov[fun ω => X ω i, fun ω => X ω j; P] = S i j ∧ MemLp (fun ω => X ω i) 2 P := by
  obtain ⟨k, A, Z, hZ, hS, hX⟩ := h
  have hs := sdist_std_of_map hZ
  have := hs.prob
  have e : ∀ i, (fun ω => X ω i) = fun ω => μ i + (A *ᵥ Z ω) i := fun i => by
    funext ω
    rw [hX ω]
    rfl
  have hg : ∀ i, HasGaussianLaw (fun ω => (A *ᵥ Z ω) i) P := (hs.mulVec_gauss A).eval
  constructor
  · rw [e i, e j, covariance_const_add_left (hg i).integrable,
      covariance_const_add_right (hg j).integrable, hs.mulVec_cov, hS]
  · rw [e i]
    exact (memLp_const _).add (hg i).memLp_two

/-- Let `X ∼ N_p(μ, Σ)`, and split `X` into two blocks `X_1` in `ℝ^{p_1}` and `X_2` in
`ℝ^{p_2}`, with `Σ` split in the same way into the blocks `Σ_11`, `Σ_12`, `Σ_21` and `Σ_22`.
Then `X_1` and `X_2` are independent if and only if `Σ_12 = 0`, that is, if each component of
`X_1` is uncorrelated with each component of `X_2`. The same holds for more than two blocks.

In Lean: the first two sentences. -/
@[book "thm:sdist-mvn-independence"]
theorem sdist_mvn_independence {p₁ p₂ : ℕ} {X : Ω → Fin (p₁ + p₂) → ℝ} {μ : Fin (p₁ + p₂) → ℝ}
    {S : Matrix (Fin (p₁ + p₂)) (Fin (p₁ + p₂)) ℝ} (h : SdistIsMvn P X μ S) :
    IndepFun (fun ω i => X ω (Fin.castAdd p₂ i)) (fun ω j => X ω (Fin.natAdd p₁ j)) P ↔
      ∀ i j, S (Fin.castAdd p₂ i) (Fin.natAdd p₁ j) = 0 := by
  constructor
  · intro hi i j
    rw [← (sdist_mvn_cov h (Fin.castAdd p₂ i) (Fin.natAdd p₁ j)).1]
    exact (hi.comp (measurable_pi_apply i) (measurable_pi_apply j)).covariance_eq_zero
      (sdist_mvn_cov h _ (Fin.natAdd p₁ j)).2 (sdist_mvn_cov h _ (Fin.natAdd p₁ j)).2
  · intro h0
    obtain ⟨k, A, Z, hZ, hS, hX⟩ := h
    have hBC : A.submatrix (Fin.castAdd p₂) id * (A.submatrix (Fin.natAdd p₁) id)ᵀ = 0 := by
      ext i j
      have h1 := h0 i j
      rw [hS] at h1
      exact h1
    have h2 := ((sdist_std_of_map hZ).indep hBC).comp
      (φ := fun v i => μ (Fin.castAdd p₂ i) + v i) (ψ := fun v j => μ (Fin.natAdd p₁ j) + v j)
      (by fun_prop) (by fun_prop)
    simp only [hX]
    exact h2

/-- Let `X ∼ N_p(μ, Σ)`, and split `X` into two blocks `X_1` in `ℝ^{p_1}` and `X_2` in
`ℝ^{p_2}`, with `Σ` split in the same way into the blocks `Σ_11`, `Σ_12`, `Σ_21` and `Σ_22`.
Then `X_1` and `X_2` are independent if and only if `Σ_12 = 0`, that is, if each component of
`X_1` is uncorrelated with each component of `X_2`. The same holds for more than two blocks.

In Lean: the last sentence, where `b i` is the number of the block of the position `i`. -/
@[book "thm:sdist-mvn-independence"]
theorem sdist_mvn_independence_blocks {p m : ℕ} {X : Ω → Fin p → ℝ} {μ : Fin p → ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} (h : SdistIsMvn P X μ S) (b : Fin p → Fin m) :
    iIndepFun (fun t ω (i : {i // b i = t}) => X ω i) P ↔ ∀ i j, b i ≠ b j → S i j = 0 := by
  constructor
  · intro hi i j hij
    rw [← (sdist_mvn_cov h i j).1]
    exact ((hi.indepFun hij).comp (measurable_pi_apply (⟨i, rfl⟩ : {i' // b i' = b i}))
      (measurable_pi_apply (⟨j, rfl⟩ : {i' // b i' = b j}))).covariance_eq_zero
      (sdist_mvn_cov h i j).2 (sdist_mvn_cov h j i).2
  · intro h0
    obtain ⟨k, A, Z, hZ, hS, hX⟩ := h
    have hB : ∀ s t, s ≠ t → A.submatrix (fun i : {i // b i = s} => (i : Fin p)) id *
        (A.submatrix (fun i : {i // b i = t} => (i : Fin p)) id)ᵀ = 0 := by
      intro s t hst
      ext i j
      have h1 := h0 i j (by rw [i.2, j.2]; exact hst)
      rw [hS] at h1
      exact h1
    have h2 := ((sdist_std_of_map hZ).iIndep_mulVec _ hB).comp
      (fun t (v : {i // b i = t} → ℝ) (i : {i // b i = t}) => μ i + v i) fun t => by fun_prop
    simp only [hX]
    exact h2

/-- Let `Z` be a standard normal vector in `ℝ^n` and let `P_1, ..., P_m` be the projection
matrices onto pairwise orthogonal subspaces `L_1, ..., L_m`. Then the vectors
`P_1 Z, ..., P_m Z` are independent, and `P_j Z ∼ N_n(0, P_j)`.

In Lean: a projection matrix is a symmetric matrix `A` with `A A = A`, and the subspaces are
orthogonal when `A_i A_j = 0`. -/
@[book "cor:sdist-independent-projections"]
theorem sdist_independent_projections {n m : ℕ} {Z : Ω → Fin n → ℝ}
    (hZ : P.map Z = sdistStdNormal n) {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hs : ∀ j, (A j)ᵀ = A j) (hi : ∀ j, A j * A j = A j) (h0 : ∀ i j, i ≠ j → A i * A j = 0) :
    iIndepFun (fun j ω => A j *ᵥ Z ω) P ∧
      ∀ j, SdistIsMvn P (fun ω => A j *ᵥ Z ω) 0 (A j) := by
  refine ⟨(sdist_std_of_map hZ).iIndep_mulVec A fun i j hij => ?_, fun j => ?_⟩
  · rw [hs, h0 i j hij]
  · refine ⟨n, A j, Z, hZ, ?_, fun ω => (zero_add _).symm⟩
    rw [hs, hi]

/-! ### Chi-squared laws -/

theorem sdist_std_id (k : ℕ) : SdistStd (sdistStdNormal k) fun z => z :=
  sdist_std_of_map Measure.map_id

theorem sdist_chiSq_prod_add (k m : ℕ) :
    ((sdistChiSq k).prod (sdistChiSq m)).map (fun x => x.1 + x.2) = sdistChiSq (k + m) := by
  have h := sdist_std_id (k + m)
  have hB : (1 : Matrix (Fin (k + m)) (Fin (k + m)) ℝ).submatrix (Fin.castAdd m) id *
      ((1 : Matrix (Fin (k + m)) (Fin (k + m)) ℝ).submatrix (Fin.castAdd m) id)ᵀ = 1 := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hC : (1 : Matrix (Fin (k + m)) (Fin (k + m)) ℝ).submatrix (Fin.natAdd k) id *
      ((1 : Matrix (Fin (k + m)) (Fin (k + m)) ℝ).submatrix (Fin.natAdd k) id)ᵀ = 1 := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hBC : (1 : Matrix (Fin (k + m)) (Fin (k + m)) ℝ).submatrix (Fin.castAdd m) id *
      ((1 : Matrix (Fin (k + m)) (Fin (k + m)) ℝ).submatrix (Fin.natAdd k) id)ᵀ = 0 := by
    ext i j
    have h1 : Fin.castAdd m i ≠ Fin.natAdd k j := fun h2 => by
      have h3 := congrArg Fin.val h2
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h3
      omega
    simp [Matrix.mul_apply, Matrix.one_apply, h1]
  have hq : ∀ k : ℕ, Measurable fun z : Fin k → ℝ => ∑ i, z i ^ 2 := fun k => by fun_prop
  have e1 : ∀ z : Fin (k + m) → ℝ,
      (1 : Matrix (Fin (k + m)) (Fin (k + m)) ℝ).submatrix (Fin.castAdd m) id *ᵥ z =
        fun i => z (Fin.castAdd m i) := fun z => funext fun i => congrFun (one_mulVec z) _
  have e2 : ∀ z : Fin (k + m) → ℝ,
      (1 : Matrix (Fin (k + m)) (Fin (k + m)) ℝ).submatrix (Fin.natAdd k) id *ᵥ z =
        fun i => z (Fin.natAdd k i) := fun z => funext fun i => congrFun (one_mulVec z) _
  have l1 := (h.orth hB).law
  have l2 := (h.orth hC).law
  have hi := (h.indep hBC).comp (hq k) (hq m)
  simp only [e1, e2] at l1 l2 hi
  have m1 : Measurable fun z : Fin (k + m) → ℝ => fun i => z (Fin.castAdd m i) := by fun_prop
  have m2 : Measurable fun z : Fin (k + m) → ℝ => fun i => z (Fin.natAdd k i) := by fun_prop
  have hi2 := (indepFun_iff_map_prod_eq_prod_map_map ((hq k).comp m1).aemeasurable
    ((hq m).comp m2).aemeasurable).1 hi
  rw [← Measure.map_map (hq k) m1, ← Measure.map_map (hq m) m2, l1, l2] at hi2
  have hp : Measurable fun x : ℝ × ℝ => x.1 + x.2 := by fun_prop
  have hi3 := congrArg (Measure.map fun x : ℝ × ℝ => x.1 + x.2) hi2
  rw [Measure.map_map hp (((hq k).comp m1).prodMk ((hq m).comp m2))] at hi3
  refine hi3.symm.trans ?_
  rw [sdistChiSq]
  congr 1
  funext z
  exact (Fin.sum_univ_add fun i => z i ^ 2).symm

/-- 1. If `U ∼ χ²(k)` and `V ∼ χ²(m)` are independent, then `U + V ∼ χ²(k + m)`.
2. If `Z_1, ..., Z_k` are independent and standard normal, then `Z_1² + ... + Z_k² ∼ χ²(k)`.

In Lean: part 1. -/
@[book "prop:sdist-chi-squared-additive"]
theorem sdist_chiSq_add {U V : Ω → ℝ} {k m : ℕ} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hUV : IndepFun U V P) (lU : P.map U = sdistChiSq k)
    (lV : P.map V = sdistChiSq m) : P.map (fun ω => U ω + V ω) = sdistChiSq (k + m) := by
  have hp : Measurable fun x : ℝ × ℝ => x.1 + x.2 := by fun_prop
  rw [← sdist_chiSq_prod_add, ← lU, ← lV,
    ← (indepFun_iff_map_prod_eq_prod_map_map hU hV).1 hUV,
    AEMeasurable.map_map_of_aemeasurable hp.aemeasurable (hU.prodMk hV)]
  rfl

/-- 1. If `U ∼ χ²(k)` and `V ∼ χ²(m)` are independent, then `U + V ∼ χ²(k + m)`.
2. If `Z_1, ..., Z_k` are independent and standard normal, then `Z_1² + ... + Z_k² ∼ χ²(k)`.

In Lean: part 2. -/
@[book "prop:sdist-chi-squared-additive"]
theorem sdist_chiSq_sum_sq {k : ℕ} {Z : Fin k → Ω → ℝ} (hZ : iIndepFun Z P)
    (hm : ∀ i, AEMeasurable (Z i) P) (hl : ∀ i, P.map (Z i) = gaussianReal 0 1) :
    P.map (fun ω => ∑ i, Z i ω ^ 2) = sdistChiSq k := by
  have := hZ.isProbabilityMeasure
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map hm).1 hZ
  simp only [hl] at h1
  have hq : Measurable fun z : Fin k → ℝ => ∑ i, z i ^ 2 := by fun_prop
  rw [sdistChiSq, sdistStdNormal, ← h1,
    AEMeasurable.map_map_of_aemeasurable hq.aemeasurable (aemeasurable_pi_iff.2 hm)]
  rfl

/-- Let `Z` be a standard normal vector in `ℝ^n`, and let `P` be the projection matrix onto a
subspace `L` of dimension `r`, with `1 ≤ r < n`. Then

1. `‖P Z‖² = Zᵀ P Z ∼ χ²(r)` and `‖(I - P) Z‖² ∼ χ²(n - r)`;
2. `P Z` and `(I - P) Z` are independent, and so are their squared lengths;
3. `r = rank P = tr P`.

In Lean: the projection matrix is a symmetric matrix `A` with `A A = A` and the rank `r`, for
any `r`. -/
@[book "thm:sdist-projection-chi-squared"]
theorem sdist_projection_chi_squared {n r : ℕ} {Z : Ω → Fin n → ℝ}
    (hZ : P.map Z = sdistStdNormal n) {A : Matrix (Fin n) (Fin n) ℝ} (hs : Aᵀ = A)
    (hi : A * A = A) (hr : A.rank = r) :
    ((∀ z, ∑ i, (A *ᵥ z) i ^ 2 = z ⬝ᵥ (A *ᵥ z)) ∧
      P.map (fun ω => ∑ i, (A *ᵥ Z ω) i ^ 2) = sdistChiSq r ∧
      P.map (fun ω => ∑ i, ((1 - A) *ᵥ Z ω) i ^ 2) = sdistChiSq (n - r)) ∧
    (IndepFun (fun ω => A *ᵥ Z ω) (fun ω => (1 - A) *ᵥ Z ω) P ∧
      IndepFun (fun ω => ∑ i, (A *ᵥ Z ω) i ^ 2) (fun ω => ∑ i, ((1 - A) *ᵥ Z ω) i ^ 2) P) ∧
    A.trace = r := by
  have h := sdist_std_of_map hZ
  have hs' : (1 - A)ᵀ = 1 - A := by rw [transpose_sub, transpose_one, hs]
  have hi' : (1 - A) * (1 - A) = 1 - A := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hi, sub_self, sub_zero]
  have ht : A.trace = r := by rw [sdist_proj_trace hs hi, hr]
  have hrn : r ≤ n := by
    have h1 := A.rank_le_width
    omega
  have ht' : (1 - A).trace = (n - r : ℕ) := by
    rw [trace_sub, trace_one, ht, Fintype.card_fin, Nat.cast_sub hrn]
  have e : ∀ {B : Matrix (Fin n) (Fin n) ℝ}, Bᵀ = B → B * B = B →
      ∀ z, ∑ i, (B *ᵥ z) i ^ 2 = z ⬝ᵥ (B *ᵥ z) := fun h1 h2 z => by
    rw [sdist_quad_eq h1 h2]
    exact sum_congr rfl fun i _ => sq _
  have h0 : A * (1 - A)ᵀ = 0 := by rw [hs', Matrix.mul_sub, Matrix.mul_one, hi, sub_self]
  have hq : Measurable fun z : Fin n → ℝ => ∑ i, z i ^ 2 := by fun_prop
  refine ⟨⟨e hs hi, ?_, ?_⟩, ⟨h.indep h0, (h.indep h0).comp hq hq⟩, ht⟩
  · simp only [e hs hi]
    exact h.quad_law hs hi ht
  · simp only [e hs' hi']
    exact h.quad_law hs' hi' ht'

/-! ### Normal samples -/

/-- The centering matrix `I - (1/n) 1 1ᵀ`. -/
def sdistCenter (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.of fun _ _ => (n : ℝ)⁻¹

theorem sdistCenter_mulVec {n : ℕ} (z : Fin n → ℝ) :
    sdistCenter n *ᵥ z = fun i => z i - descMean z := by
  rw [sdistCenter, sub_mulVec, one_mulVec]
  funext i
  simp only [Pi.sub_apply, mulVec, dotProduct, of_apply]
  rw [← mul_sum, descMean, div_eq_inv_mul]

theorem sdistCenter_transpose (n : ℕ) : (sdistCenter n)ᵀ = sdistCenter n := by
  rw [sdistCenter, transpose_sub, transpose_one]
  rfl

theorem sdistCenter_mul_self {n : ℕ} (hn : 0 < n) :
    sdistCenter n * sdistCenter n = sdistCenter n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h1 : (Matrix.of fun _ _ => (n : ℝ)⁻¹ : Matrix (Fin n) (Fin n) ℝ) *
      (Matrix.of fun _ _ => (n : ℝ)⁻¹) = Matrix.of fun _ _ => (n : ℝ)⁻¹ := by
    ext i j
    simp only [Matrix.mul_apply, of_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  rw [sdistCenter, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, h1, sub_self,
    sub_zero]

theorem sdistCenter_trace {n : ℕ} (hn : 0 < n) : (sdistCenter n).trace = (n - 1 : ℕ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [sdistCenter, trace_sub, trace_one, Nat.cast_sub hn, Fintype.card_fin, Nat.cast_one]
  simp only [trace, diag_apply, of_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_inv_cancel₀ hn0]

theorem sdistCenter_quad {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) :
    z ⬝ᵥ (sdistCenter n *ᵥ z) = ∑ i, (z i - descMean z) ^ 2 := by
  rw [sdist_quad_eq (sdistCenter_transpose n) (sdistCenter_mul_self hn), sdistCenter_mulVec]
  exact sum_congr rfl fun i _ => (sq _).symm

/-- The weights `1/n` of the mean. -/
theorem sdist_mean_dot {n : ℕ} (z : Fin n → ℝ) : (fun _ => (n : ℝ)⁻¹) ⬝ᵥ z = descMean z := by
  rw [dotProduct, ← mul_sum, descMean, div_eq_inv_mul]

theorem sdist_mean_dot_self {n : ℕ} (hn : 0 < n) :
    (fun _ : Fin n => (n : ℝ)⁻¹) ⬝ᵥ (fun _ => (n : ℝ)⁻¹) = (n : ℝ)⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [sdist_mean_dot, descMean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hn0]

theorem sdistCenter_const {n : ℕ} (hn : 0 < n) (c : ℝ) : sdistCenter n *ᵥ (fun _ => c) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [sdistCenter_mulVec]
  funext i
  rw [descMean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hn0, sub_self]
  rfl

/-- The mean of the data `x = m + s z`. -/
theorem descMean_affine {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ≠ 0) (m : ℝ) (x : Fin n → ℝ) :
    descMean x = m + s * descMean fun i => (x i - m) / s := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [descMean, descMean, ← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

/-- The sample variance of the data `x = m + s z`. -/
theorem descSampleVar_affine {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ≠ 0) (m : ℝ)
    (x : Fin n → ℝ) : descSampleVar x =
      s ^ 2 * ((fun i => (x i - m) / s) ⬝ᵥ (sdistCenter n *ᵥ fun i => (x i - m) / s) /
        (n - 1 : ℕ)) := by
  rw [sdistCenter_quad hn, descSampleVar, Nat.cast_sub hn, Nat.cast_one, mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [descMean_affine hn hs m x]
  field_simp
  ring

/-- The standard normal vector of a normal sample. -/
theorem sdist_sample_std {n : ℕ} {X : Fin n → Ω → ℝ} {μ : ℝ} {σ : ℝ≥0} (hσ : σ ≠ 0)
    (hX : DescIidSample P X (gaussianReal μ (σ ^ 2))) :
    SdistStd P fun ω i => (X i ω - μ) / σ :=
  sdist_std_of_iIndep (m := fun _ => μ) hX.2.1 (fun i => (hX.1 i).aemeasurable) hσ hX.2.2

/-- The coordinates of the product measure `ν^n` are an i.i.d. sample from `ν`. -/
theorem sdist_pi_sample (n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    DescIidSample (Measure.pi fun _ : Fin n => ν) (fun i x => x i) ν := by
  have hl : ∀ i, (Measure.pi fun _ : Fin n => ν).map (fun x => x i) = ν := fun i => by
    have h1 := Measure.pi_map_eval (μ := fun _ : Fin n => ν) i
    simpa using h1
  refine ⟨fun i => measurable_pi_apply i, ?_, hl⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (measurable_pi_apply i).aemeasurable]
  simp only [hl]
  exact Measure.map_id

/-- The mean of a normal sample with `n ≥ 1` has the law `N(μ, σ²/n)`. -/
theorem sdist_mean_law {n : ℕ} (hn0 : 0 < n) {X : Fin n → Ω → ℝ} {μ : ℝ} {σ : ℝ≥0}
    (hσ : σ ≠ 0) (hX : DescIidSample P X (gaussianReal μ (σ ^ 2))) :
    P.map (fun ω => descMean fun i => X i ω) = gaussianReal μ (σ ^ 2 / n) := by
  have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  have h := sdist_sample_std hσ hX
  have hd := h.dot_law fun _ => (n : ℝ)⁻¹
  have hdm := (h.dot_gauss fun _ => (n : ℝ)⁻¹).aemeasurable
  rw [sdist_mean_dot_self hn0] at hd
  have eM : (fun ω => descMean fun i => X i ω) = (fun y => μ + σ * y) ∘
      fun ω => (fun _ => (n : ℝ)⁻¹) ⬝ᵥ fun i => (X i ω - μ) / σ := by
    funext ω
    rw [Function.comp_apply, sdist_mean_dot]
    exact descMean_affine hn0 hσ' μ _
  have mM : Measurable fun y : ℝ => μ + σ * y := by fun_prop
  have e1 : (fun y : ℝ => μ + σ * y) = (fun y => μ + y) ∘ fun y => (σ : ℝ) * y := rfl
  rw [eM, ← AEMeasurable.map_map_of_aemeasurable mM.aemeasurable hdm, hd, e1,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add]
  congr 1
  ext
  simp [div_eq_mul_inv]

/-- Let `X_1, ..., X_n` be i.i.d. `N(μ, σ²)` with `n ≥ 2`, and let `X̄` and `S²` be the sample
mean and the sample variance. Then

1. `X̄ ∼ N(μ, σ²/n)`;
2. `(n - 1) S² / σ² ∼ χ²(n - 1)`;
3. `X̄` and `S²` are independent. -/
@[book "thm:sdist-normal-sample"]
theorem sdist_normal_sample {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {μ : ℝ} {σ : ℝ≥0}
    (hσ : σ ≠ 0) (hX : DescIidSample P X (gaussianReal μ (σ ^ 2))) :
    P.map (fun ω => descMean fun i => X i ω) = gaussianReal μ (σ ^ 2 / n) ∧
      P.map (fun ω => (n - 1 : ℕ) * descSampleVar (fun i => X i ω) / (σ : ℝ) ^ 2) =
        sdistChiSq (n - 1) ∧
      IndepFun (fun ω => descMean fun i => X i ω) (fun ω => descSampleVar fun i => X i ω) P := by
  have hn0 : 0 < n := by omega
  have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n - 1 := by omega
    positivity
  have h := sdist_sample_std hσ hX
  have hi := h.indep_dot_quad (sdistCenter_transpose n) (sdistCenter_mul_self hn0)
    (sdistCenter_const hn0 (n : ℝ)⁻¹)
  have hq := h.quad_law (sdistCenter_transpose n) (sdistCenter_mul_self hn0)
    (sdistCenter_trace hn0)
  have eM : (fun ω => descMean fun i => X i ω) = (fun y => μ + σ * y) ∘
      fun ω => (fun _ => (n : ℝ)⁻¹) ⬝ᵥ fun i => (X i ω - μ) / σ := by
    funext ω
    rw [Function.comp_apply, sdist_mean_dot]
    exact descMean_affine hn0 hσ' μ _
  have eS : (fun ω => descSampleVar fun i => X i ω) = (fun y => (σ : ℝ) ^ 2 * (y / (n - 1 : ℕ))) ∘
      fun ω => (fun i => (X i ω - μ) / σ) ⬝ᵥ (sdistCenter n *ᵥ fun i => (X i ω - μ) / σ) := by
    funext ω
    exact descSampleVar_affine hn0 hσ' μ _
  have mM : Measurable fun y : ℝ => μ + σ * y := by fun_prop
  have mS : Measurable fun y : ℝ => (σ : ℝ) ^ 2 * (y / (n - 1 : ℕ)) := by fun_prop
  refine ⟨?_, ?_, ?_⟩
  · exact sdist_mean_law hn0 hσ hX
  · refine Eq.trans ?_ hq
    congr 1
    funext ω
    rw [descSampleVar_affine hn0 hσ' μ]
    field_simp
  · rw [eM, eS]
    exact hi.comp mM mS

/-- Let `X_1, ..., X_n` be i.i.d. `N(μ, σ²)` with `n ≥ 2`. Then
`√n (X̄ - μ) / S ∼ t(n - 1)`. -/
@[book "cor:sdist-t-normal-sample"]
theorem sdist_t_normal_sample {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {μ : ℝ} {σ : ℝ≥0}
    (hσ : σ ≠ 0) (hX : DescIidSample P X (gaussianReal μ (σ ^ 2))) :
    P.map (fun ω => √n * ((descMean fun i => X i ω) - μ) / descSampleSd fun i => X i ω) =
      sdistT (n - 1) := by
  have hn0 : 0 < n := by omega
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hs : (0 : ℝ) < √n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn0)
  have h := sdist_sample_std hσ hX
  have ht := h.t_law (sdistCenter_transpose n) (sdistCenter_mul_self hn0)
    (sdistCenter_trace hn0) (sdistCenter_const hn0 (n : ℝ)⁻¹) (s := (√n)⁻¹) (inv_pos.2 hs)
    (by rw [sdist_mean_dot_self hn0, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)])
  refine Eq.trans ?_ ht
  congr 1
  funext ω
  rw [sdist_mean_dot, descSampleSd, descSampleVar_affine hn0 hσ'.ne' μ,
    descMean_affine hn0 hσ'.ne' μ fun i => X i ω, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hσ'.le, add_sub_cancel_left, div_inv_eq_mul, mul_left_comm,
    mul_div_mul_left _ _ hσ'.ne', mul_comm (√(n : ℝ))]

end NormalTheory

section Quantiles

open Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

instance (k : ℕ) : IsProbabilityMeasure (sdistChiSq k) := by
  unfold sdistChiSq
  infer_instance

/-- The law `χ²(k)` with `k ≥ 1` has no atoms. -/
theorem sdistChiSq_singleton {k : ℕ} (hk : 0 < k) (a : ℝ) : sdistChiSq k {a} = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 1 + m := ⟨k - 1, by omega⟩
  have hp : Measurable fun x : ℝ × ℝ => x.1 + x.2 := by fun_prop
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have h1 : ∀ b, sdistChiSq 1 {b} = 0 := by
    intro b
    have hf : Measurable fun z : Fin 1 → ℝ => ∑ i, z i ^ 2 := by fun_prop
    rw [sdistChiSq, Measure.map_apply hf (measurableSet_singleton b)]
    have h2 : Set.Finite {x : ℝ | x ^ 2 = b} := by
      refine (Set.toFinite {√b, -√b}).subset fun x hx => ?_
      have hx' : x ^ 2 = b := hx
      rw [← hx', Real.sqrt_sq_eq_abs]
      rcases abs_choice x with h | h <;> simp [h]
    have h3 := Measure.pi_map_eval (μ := fun _ : Fin 1 => gaussianReal 0 1) 0
    have h4 : (sdistStdNormal 1).map (fun z => z 0) = gaussianReal 0 1 :=
      h3.trans (by simp)
    have h5 := h2.measure_zero (gaussianReal 0 1)
    rw [← h4, Measure.map_apply (measurable_pi_apply 0) h2.measurableSet] at h5
    simpa [Set.preimage] using h5
  rw [← sdist_chiSq_prod_add, Measure.map_apply hp (measurableSet_singleton a),
    Measure.prod_apply_symm (hp (measurableSet_singleton a))]
  refine (lintegral_congr fun y => ?_).trans lintegral_zero
  have h6 : (fun x => (x, y)) ⁻¹' ((fun x : ℝ × ℝ => x.1 + x.2) ⁻¹' {a}) = {a - y} := by
    ext x
    simp [eq_sub_iff_add_eq]
  rw [h6, h1]

/-- The law `t(r)` is symmetric. -/
theorem sdistT_map_neg (r : ℕ) : (sdistT r).map (fun x => -x) = sdistT r := by
  have h1 : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hm : Measurable fun x : ℝ × ℝ => x.1 / √(x.2 / r) := by fun_prop
  have h2 := Measure.map_prod_map (gaussianReal 0 1) (sdistChiSq r)
    (measurable_neg (G := ℝ)) measurable_id
  rw [Measure.map_id] at h2
  have h3 : (gaussianReal 0 1).map (Neg.neg : ℝ → ℝ) = gaussianReal 0 1 := h1
  rw [h3] at h2
  rw [sdistT, Measure.map_map measurable_neg hm]
  conv_rhs => rw [h2, Measure.map_map hm (measurable_neg.prodMap measurable_id)]
  congr 1
  funext x
  simp [neg_div]

instance (r : ℕ) : IsProbabilityMeasure (sdistT r) := by
  unfold sdistT
  infer_instance

/-- A symmetric law `G` with `G((q, ∞)) = α/2` gives the measure `1 - α` to `[-q, q]`. -/
theorem sdist_symm_Icc {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : G.map (fun x => -x) = G) {q α : ℝ} (hα : α < 1) (hq : G.real (Set.Ioi q) = α / 2) :
    0 ≤ q ∧ G.real (Set.Icc (-q) q) = 1 - α := by
  have h1 : G.real (Set.Iio (-q)) = α / 2 := by
    rw [← hq]
    conv_rhs => rw [← hG, map_measureReal_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext x
    simp
  have h0 : 0 ≤ q := by
    by_contra h
    have h2 : (Set.univ : Set ℝ) ⊆ Set.Ioi q ∪ Set.Iio (-q) := by
      intro x _
      rcases lt_or_ge q x with hx | hx
      · exact Or.inl hx
      · exact Or.inr (show x < -q by linarith [not_le.1 h])
    have h3 := (measureReal_mono (μ := G) h2).trans (measureReal_union_le _ _)
    rw [probReal_univ, h1, hq] at h3
    linarith
  refine ⟨h0, ?_⟩
  have h2 : (Set.Icc (-q) q)ᶜ = Set.Ioi q ∪ Set.Iio (-q) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Ioi, Set.mem_Iio]
    rw [not_and_or, not_le, not_le, or_comm]
  have hd : Disjoint (Set.Ioi q) (Set.Iio (-q)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have h3 : q < x := hx
    have h4 : x < -q := hx'
    linarith
  have h3 := probReal_compl_eq_one_sub (μ := G) (measurableSet_Icc (a := -q) (b := q))
  rw [h2, measureReal_union hd measurableSet_Iio, h1, hq] at h3
  linarith

namespace SdistStd

variable {ι : Type*} [Fintype ι] {Z : Ω → ι → ℝ}

/-- The quadratic form of a projection matrix of rank `r ≥ 1` is positive, up to a null set. -/
theorem quad_pos (h : SdistStd P Z) {A : Matrix ι ι ℝ} (hs : Aᵀ = A) (hi : A * A = A) {r : ℕ}
    (hr : 0 < r) (ht : A.trace = r) : ∀ᵐ ω ∂P, 0 < Z ω ⬝ᵥ (A *ᵥ Z ω) := by
  have h1 := sdistChiSq_singleton hr 0
  rw [← h.quad_law hs hi ht, Measure.map_apply_of_aemeasurable (h.quad_aemeas A)
    (measurableSet_singleton 0)] at h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with ω hω
  refine lt_of_le_of_ne ?_ fun h2 => hω h2.symm
  rw [sdist_quad_eq hs hi]
  exact sum_nonneg fun i _ => mul_self_nonneg _

/-- The event with the exact probability `1 - α` behind each `t` interval. -/
theorem t_cover (h : SdistStd P Z) {A : Matrix ι ι ℝ} (hs : Aᵀ = A) (hi : A * A = A) {r : ℕ}
    (hr : 0 < r) (ht : A.trace = r) {c : ι → ℝ} (h0 : A *ᵥ c = 0) {s : ℝ} (hs0 : 0 < s)
    (hc : c ⬝ᵥ c = s ^ 2) {q α : ℝ} (hα : α < 1) (hq : (sdistT r).real (Set.Ioi q) = α / 2) :
    P.real {ω | |c ⬝ᵥ Z ω| ≤ q * s * √(Z ω ⬝ᵥ (A *ᵥ Z ω) / r)} = 1 - α := by
  have hm : AEMeasurable (fun ω => c ⬝ᵥ Z ω / s / √(Z ω ⬝ᵥ (A *ᵥ Z ω) / r)) P :=
    ((h.dot_gauss c).aemeasurable.div_const s).div
      ((h.quad_aemeas A).div_const _).sqrt
  have h1 := (sdist_symm_Icc (sdistT_map_neg r) hα hq).2
  rw [← h.t_law hs hi ht h0 hs0 hc, measureReal_def,
    Measure.map_apply_of_aemeasurable hm measurableSet_Icc, ← measureReal_def] at h1
  rw [← h1]
  refine measureReal_congr ?_
  filter_upwards [h.quad_pos hs hi hr ht] with ω hω
  have h2 : 0 < √(Z ω ⬝ᵥ (A *ᵥ Z ω) / r) := Real.sqrt_pos.2 (div_pos hω (Nat.cast_pos.2 hr))
  change |c ⬝ᵥ Z ω| ≤ q * s * √(Z ω ⬝ᵥ (A *ᵥ Z ω) / r) ↔
    c ⬝ᵥ Z ω / s / √(Z ω ⬝ᵥ (A *ᵥ Z ω) / r) ∈ Set.Icc (-q) q
  rw [Set.mem_Icc, ← abs_le, abs_div, abs_div, abs_of_pos hs0, abs_of_pos h2, div_le_iff₀ h2,
    div_le_iff₀ hs0]
  exact iff_of_eq (by ring_nf)

/-- The one-sided event behind each `t` test. -/
theorem t_upper (h : SdistStd P Z) {A : Matrix ι ι ℝ} (hs : Aᵀ = A) (hi : A * A = A) {r : ℕ}
    (hr : 0 < r) (ht : A.trace = r) {c : ι → ℝ} (h0 : A *ᵥ c = 0) {s : ℝ} (hs0 : 0 < s)
    (hc : c ⬝ᵥ c = s ^ 2) (q : ℝ) :
    P.real {ω | q * s * √(Z ω ⬝ᵥ (A *ᵥ Z ω) / r) < c ⬝ᵥ Z ω} =
      (sdistT r).real (Set.Ioi q) := by
  have hm : AEMeasurable (fun ω => c ⬝ᵥ Z ω / s / √(Z ω ⬝ᵥ (A *ᵥ Z ω) / r)) P :=
    ((h.dot_gauss c).aemeasurable.div_const s).div
      ((h.quad_aemeas A).div_const _).sqrt
  rw [← h.t_law hs hi ht h0 hs0 hc, measureReal_def (Measure.map _ _),
    Measure.map_apply_of_aemeasurable hm measurableSet_Ioi, ← measureReal_def]
  refine measureReal_congr ?_
  filter_upwards [h.quad_pos hs hi hr ht] with ω hω
  have h2 : 0 < √(Z ω ⬝ᵥ (A *ᵥ Z ω) / r) := Real.sqrt_pos.2 (div_pos hω (Nat.cast_pos.2 hr))
  change q * s * √(Z ω ⬝ᵥ (A *ᵥ Z ω) / r) < c ⬝ᵥ Z ω ↔
    c ⬝ᵥ Z ω / s / √(Z ω ⬝ᵥ (A *ᵥ Z ω) / r) ∈ Set.Ioi q
  rw [Set.mem_Ioi, lt_div_iff₀ h2, lt_div_iff₀ hs0]
  exact iff_of_eq (by ring_nf)

end SdistStd

theorem sdist_trace_blocks {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι ι ℝ)
    (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Two normal samples with the same variance: the difference of the means and the pooled sum
of squares, in terms of one standard normal vector. -/
theorem sdist_two_sample {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {X : Fin m → Ω → ℝ}
    {Y : Fin n → Ω → ℝ} {μ₁ μ₂ : ℝ} {σ : ℝ≥0} (hσ : σ ≠ 0) (hi : iIndepFun (Sum.elim X Y) P)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (lX : ∀ i, P.map (X i) = gaussianReal μ₁ (σ ^ 2))
    (lY : ∀ j, P.map (Y j) = gaussianReal μ₂ (σ ^ 2)) :
    ∃ (Z : Ω → Fin m ⊕ Fin n → ℝ) (A : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)
      (c : Fin m ⊕ Fin n → ℝ), SdistStd P Z ∧ Aᵀ = A ∧ A * A = A ∧
      A.trace = (m - 1 + (n - 1) : ℕ) ∧ A *ᵥ c = 0 ∧ c ⬝ᵥ c = √(1 / m + 1 / n) ^ 2 ∧
      (∀ ω, (descMean fun i => X i ω) - (descMean fun j => Y j ω) =
        μ₁ - μ₂ + σ * (c ⬝ᵥ Z ω)) ∧
      ∀ ω, ((m - 1 : ℕ) * (descSampleVar fun i => X i ω) +
        (n - 1 : ℕ) * (descSampleVar fun j => Y j ω)) = (σ : ℝ) ^ 2 * (Z ω ⬝ᵥ (A *ᵥ Z ω)) := by
  have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  have h := sdist_std_of_iIndep (m := Sum.elim (fun _ => μ₁) fun _ => μ₂) hi
    (Sum.forall.2 ⟨fun i => (hX i).aemeasurable, fun j => (hY j).aemeasurable⟩) hσ
    (Sum.forall.2 ⟨lX, lY⟩)
  have eZ : ∀ ω, (fun i => (Sum.elim X Y i ω - Sum.elim (fun _ => μ₁) (fun _ => μ₂) i) / (σ : ℝ))
      = Sum.elim (fun i => (X i ω - μ₁) / σ) fun j => (Y j ω - μ₂) / σ := by
    intro ω
    funext i
    rcases i with i | j <;> rfl
  have ev : ∀ {k : ℕ}, 0 < k → ∀ (x : Fin k → ℝ) (μ : ℝ), (k - 1 : ℕ) * descSampleVar x =
      (σ : ℝ) ^ 2 * ((fun i => (x i - μ) / σ) ⬝ᵥ (sdistCenter k *ᵥ fun i => (x i - μ) / σ)) := by
    intro k hk x μ
    rcases Nat.eq_zero_or_pos (k - 1) with h0 | h0
    · obtain rfl : k = 1 := by omega
      rw [sdistCenter_quad hk]
      simp [descMean]
    · have h1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [descSampleVar_affine hk hσ' μ x]
      field_simp
  refine ⟨_, fromBlocks (sdistCenter m) 0 0 (sdistCenter n),
    Sum.elim (fun _ => (m : ℝ)⁻¹) fun _ => -(n : ℝ)⁻¹, h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fromBlocks_transpose, sdistCenter_transpose, sdistCenter_transpose, transpose_zero,
      transpose_zero]
  · rw [fromBlocks_multiply, sdistCenter_mul_self hm, sdistCenter_mul_self hn]
    simp
  · rw [sdist_trace_blocks, sdistCenter_trace hm, sdistCenter_trace hn, Nat.cast_add]
  · rw [fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add]
    rw [sdistCenter_const hm, sdistCenter_const hn]
    funext i
    rcases i with i | j <;> rfl
  · rw [sumElim_dotProduct_sumElim, sdist_mean_dot_self hm, Real.sq_sqrt (by positivity)]
    have h1 : (fun _ : Fin n => -(n : ℝ)⁻¹) = -fun _ => (n : ℝ)⁻¹ := rfl
    rw [h1, neg_dotProduct_neg, sdist_mean_dot_self hn, one_div, one_div]
  · intro ω
    have h1 : (fun _ : Fin n => -(n : ℝ)⁻¹) = -fun _ => (n : ℝ)⁻¹ := rfl
    rw [eZ, sumElim_dotProduct_sumElim, sdist_mean_dot, h1, neg_dotProduct, sdist_mean_dot,
      descMean_affine hm hσ' μ₁ fun i => X i ω, descMean_affine hn hσ' μ₂ fun j => Y j ω]
    ring
  · intro ω
    rw [eZ, fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add]
    rw [sumElim_dotProduct_sumElim, ev hm _ μ₁, ev hn _ μ₂, mul_add]

end Quantiles

/-! ### The moment generating function of the chi-squared law -/

section Mgf

/-- For a standard normal variable `Z` and `t < 1/2`, the mean of `exp(t Z²)` is
`(1 - 2t)^(-1/2)`. -/
theorem sdist_integral_exp_sq {t : ℝ} (ht : t < 1 / 2) :
    ∫ x, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) = (√(1 - 2 * t))⁻¹ := by
  have h0 : 0 < 1 - 2 * t := by linarith
  have e : ∀ x : ℝ, gaussianPDFReal 0 1 x * Real.exp (t * x ^ 2) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * t) / 2) * x ^ 2) := fun x => by
    rw [gaussianPDFReal, mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, e]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_inv,
    ← Real.sqrt_mul (inv_nonneg.2 (by positivity))]
  congr 1
  have := Real.pi_ne_zero
  field_simp

/-- For independent standard normal variables `Z_i` and numbers `d_i` with `t d_i < 1/2`, the
mean of `exp(t ∑ d_i Z_i²)` is the product of the numbers `(1 - 2 t d_i)^(-1/2)`. -/
theorem sdist_integral_exp_quad {ι : Type*} [Fintype ι] {d : ι → ℝ} {t : ℝ}
    (ht : ∀ i, t * d i < 1 / 2) :
    ∫ z, Real.exp (t * ∑ i, d i * z i ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∏ i, (√(1 - 2 * (t * d i)))⁻¹ := by
  have e : ∀ z : ι → ℝ, Real.exp (t * ∑ i, d i * z i ^ 2) =
      ∏ i, Real.exp (t * d i * z i ^ 2) := fun z => by
    rw [← Real.exp_sum, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [integral_fintype_prod_eq_prod fun i (x : ℝ) => Real.exp (t * d i * x ^ 2)]
  exact prod_congr rfl fun i _ => sdist_integral_exp_sq (ht i)

theorem sdist_chiSq_integral_exp (k : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    ∫ x, Real.exp (t * x) ∂(sdistChiSq k) = (√(1 - 2 * t))⁻¹ ^ k := by
  have h := sdist_integral_exp_quad (ι := Fin k) (d := fun _ => 1) (t := t)
    fun _ => by rwa [mul_one]
  simp only [one_mul, mul_one, prod_const, card_univ, Fintype.card_fin] at h
  have hm : Measurable fun z : Fin k → ℝ => ∑ i, z i ^ 2 := by fun_prop
  rw [sdistChiSq, integral_map hm.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  exact h

theorem sdist_chiSq_integrable_exp (k : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x => Real.exp (t * x)) (sdistChiSq k) := by
  by_contra h
  have h1 := sdist_chiSq_integral_exp k ht
  rw [integral_undef h] at h1
  have h0 : 0 < 1 - 2 * t := by linarith
  have h2 : 0 < (√(1 - 2 * t))⁻¹ ^ k := by positivity
  exact h2.ne h1

/-- The mean and the variance of a law on the line, from its cumulant generating function near
0. -/
theorem sdist_moments_of_cgf {G : Measure ℝ} [IsProbabilityMeasure G] {f f' : ℝ → ℝ} {v : ℝ}
    (hi : ∀ t : ℝ, t < 1 / 2 → Integrable (fun x => Real.exp (t * x)) G)
    (hc : ∀ t : ℝ, t < 1 / 2 → cgf id G t = f t)
    (hf : ∀ t : ℝ, t < 1 / 2 → HasDerivAt f (f' t) t) (hf' : HasDerivAt f' v 0) :
    ∫ x, x ∂G = f' 0 ∧ Var[id; G] = v := by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id G) := by
    refine interior_mono (s := Set.Iio (1 / 2)) (fun t ht => hi t (Set.mem_Iio.1 ht)) ?_
    rw [interior_Iio]
    exact h2
  have hd : ∀ t : ℝ, t < 1 / 2 → deriv (cgf id G) t = f' t := fun t ht => by
    have h1 : cgf id G =ᶠ[nhds t] f := by
      filter_upwards [Iio_mem_nhds ht] with s hs using hc s hs
    rw [h1.deriv_eq, (hf t ht).deriv]
  have hm : ∫ x, x ∂G = f' 0 := by
    have h1 := deriv_cgf_zero h0
    rw [hd 0 h2, probReal_univ, div_one] at h1
    exact h1.symm
  refine ⟨hm, ?_⟩
  have h1 := iteratedDeriv_two_cgf_eq_integral h0
  have h3 : deriv (cgf id G) =ᶠ[nhds 0] f' := by
    filter_upwards [Iio_mem_nhds h2] with s hs using hd s hs
  rw [iteratedDeriv_succ, iteratedDeriv_one, h3.deriv_eq, hf'.deriv, hd 0 h2, mgf_zero,
    div_one] at h1
  rw [variance_eq_integral measurable_id.aemeasurable, h1]
  simp only [id, zero_mul, Real.exp_zero, mul_one, hm]

/-- Let `V ∼ χ²(k)`. Then `M_V(t) = (1 - 2t)^(-k/2)` for `t < 1/2`, and `E[V] = k`,
`Var(V) = 2k`. -/
@[book "prop:sdist-chi-squared-mgf"]
theorem sdist_chi_squared_mgf (k : ℕ) :
    (∀ t : ℝ, t < 1 / 2 → mgf id (sdistChiSq k) t = (1 - 2 * t) ^ (-(k : ℝ) / 2)) ∧
      ∫ x, x ∂(sdistChiSq k) = k ∧ Var[id; sdistChiSq k] = 2 * k := by
  have hr : ∀ t : ℝ, t < 1 / 2 →
      mgf id (sdistChiSq k) t = (1 - 2 * t) ^ (-(k : ℝ) / 2) := fun t ht => by
    have h0 : 0 < 1 - 2 * t := by linarith
    refine (sdist_chiSq_integral_exp k ht).trans ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h0.le, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    congr 1
    ring
  have : IsProbabilityMeasure (sdistChiSq k) := by
    unfold sdistChiSq
    infer_instance
  have hs : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
  have h1 := sdist_moments_of_cgf (G := sdistChiSq k) (v := 2 * k)
    (f := fun t => -(k : ℝ) / 2 * Real.log (1 - 2 * t))
    (f' := fun t => -(k : ℝ) / 2 * (-2 / (1 - 2 * t)))
    (fun t ht => sdist_chiSq_integrable_exp k ht)
    (fun t ht => by rw [cgf, hr t ht, Real.log_rpow (by linarith)])
    (fun t ht => ((hs t).log (by linarith)).const_mul _)
    (by
      have h2 := ((hasDerivAt_const (0 : ℝ) (-2 : ℝ)).div (hs 0) (by norm_num)).const_mul
        (-(k : ℝ) / 2)
      convert h2 using 1
      norm_num
      ring)
  refine ⟨hr, h1.1.trans ?_, h1.2⟩
  norm_num

end Mgf

/-! ### The square of a `t` variable -/

theorem sdist_chiSq_nonneg (k : ℕ) : ∀ᵐ u ∂sdistChiSq k, 0 ≤ u := by
  have hm : Measurable fun z : Fin k → ℝ => ∑ i, z i ^ 2 := by fun_prop
  rw [sdistChiSq]
  exact (ae_map_iff hm.aemeasurable measurableSet_Ici).2
    (ae_of_all _ fun z => sum_nonneg fun i _ => sq_nonneg _)

theorem sdist_chiSq_one : sdistChiSq 1 = (gaussianReal 0 1).map fun x => x ^ 2 := by
  have h := (sdist_std_id 1).eval_law 0
  rw [← h, Measure.map_map (by fun_prop) (by fun_prop), sdistChiSq]
  congr 1
  funext z
  simp

/-- 1. If `T ∼ t(k)`, then `T² ∼ F(1, k)`. So `F_{1,k,α} = t_{k,α/2}²`.

In Lean: part 1 as an equation of laws, and for the upper points: if `P(T > t) = α/2`, then
`P(F > t²) = α` for `F ∼ F(1, k)`.

Partial: The equation `F_{m,n,1-α} = 1 / F_{n,m,α}` for the upper points is left out. -/
@[book "prop:sdist-t-squared-f"]
theorem sdist_t_sq (k : ℕ) : (sdistT k).map (fun x => x ^ 2) = sdistF 1 k ∧
    ∀ t α : ℝ, α < 1 → (sdistT k).real (Set.Ioi t) = α / 2 →
      (sdistF 1 k).real (Set.Ioi (t ^ 2)) = α := by
  have h1 : (sdistT k).map (fun x => x ^ 2) = sdistF 1 k := by
    have e : (sdistChiSq 1).prod (sdistChiSq k) =
        ((gaussianReal 0 1).prod (sdistChiSq k)).map
          (Prod.map (fun x : ℝ => x ^ 2) fun u : ℝ => u) := by
      rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_id',
        sdist_chiSq_one]
    have hg : Measurable fun x : ℝ × ℝ => x.1 / (1 : ℕ) / (x.2 / k) := by fun_prop
    rw [sdistT, sdistF, e, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map hg (by fun_prop)]
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (sdist_chiSq_nonneg k)] with x hx
    have h2 : 0 ≤ x.2 / k := div_nonneg hx (Nat.cast_nonneg k)
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, Nat.cast_one, div_one]
    rw [div_pow, Real.sq_sqrt h2]
  refine ⟨h1, fun t α hα ht => ?_⟩
  obtain ⟨h0, h2⟩ := sdist_symm_Icc (sdistT_map_neg k) hα ht
  rw [← h1, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  have h3 : (fun x : ℝ => x ^ 2) ⁻¹' Set.Ioi (t ^ 2) = (Set.Icc (-t) t)ᶜ := by
    ext x
    rw [Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le,
      sq_lt_sq, abs_of_nonneg h0]
  rw [h3, probReal_compl_eq_one_sub measurableSet_Icc, h2]
  ring

/-! ### Large samples -/

section LargeSamples

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- Convergence in distribution to a constant gives convergence in probability. -/
theorem sdist_tendstoInMeasure_of_const {W : ℕ → Ω → ℝ} {c : ℝ}
    (h : TendstoInDistribution W atTop (fun _ : Ω' => c) (fun _ => P) P') :
    TendstoInMeasure P W atTop fun _ => c := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  set f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => min |x - c| 1) (by fun_prop) 1 fun x => by
      rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
      exact min_le_right _ _ with hf
  have hfx : ∀ x, f x = min |x - c| 1 := fun _ => rfl
  have h1 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
    h.aemeasurable_limit).1 h f
  simp only [hfx, sub_self, abs_zero, integral_const, probReal_univ, one_smul] at h1
  rw [min_eq_left zero_le_one] at h1
  have hm : 0 < min ε 1 := lt_min hε one_pos
  have h2 := h1.div_const (min ε 1)
  rw [zero_div] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => measureReal_nonneg) fun n => ?_
  have hi : Integrable (fun ω => min |W n ω - c| 1) P := by
    refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ω => ?_)
    · exact (Continuous.measurable (f := fun x : ℝ => min |x - c| 1)
        (by fun_prop)).comp_aemeasurable (h.forall_aemeasurable n) |>.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
      exact min_le_right _ _
  have h3 := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω => le_min (abs_nonneg (W n ω - c)) zero_le_one) hi (min ε 1)
  dsimp only
  rw [le_div_iff₀ hm, mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => ?_) hm.le).trans h3
  have h4 : ε ≤ |W n ω - c| := by
    rw [← Real.dist_eq]
    exact hω
  exact min_le_min_right 1 h4

omit [IsProbabilityMeasure P] in
theorem sdist_tendstoInMeasure_comp {W : ℕ → Ω → ℝ} {c : ℝ} {h : ℝ → ℝ} (hh : ContinuousAt h c)
    (hW : TendstoInMeasure P W atTop fun _ => c) :
    TendstoInMeasure P (fun n ω => h (W n ω)) atTop fun _ => h c := by
  rw [tendstoInMeasure_iff_dist] at hW ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hh ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hW δ hδ)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  by_contra hc
  exact absurd (hball (not_le.1 hc)) (not_lt.2 hω)

/-- Let `√n (Y_n - θ)` converge in distribution to `N(0, τ²)`, and let `g` be differentiable at
`θ`. Then `√n (g(Y_n) - g(θ))` converges in distribution to `N(0, g'(θ)² τ²)`. When
`g'(θ) = 0`, the limit is the point `0`.

In Lean: `Z` is a variable with the law `N(0, τ²)`, the limit is the variable `g'(θ) Z`, and the
last part gives its law. The function `g` is measurable. The law `N(0, 0)` of Mathlib is the
unit mass at `0`. -/
@[book "prop:sdist-delta-method"]
theorem sdist_delta_method {Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {θ : ℝ} {τ : ℝ≥0} {g : ℝ → ℝ}
    (hY : ∀ n, AEMeasurable (Y n) P)
    (h : TendstoInDistribution (fun (n : ℕ) ω => √n * (Y n ω - θ)) atTop Z (fun _ => P) P')
    (hZ : P'.map Z = gaussianReal 0 (τ ^ 2)) (hgm : Measurable g)
    (hg : DifferentiableAt ℝ g θ) :
    TendstoInDistribution (fun (n : ℕ) ω => √n * (g (Y n ω) - g θ)) atTop
        (fun ω => deriv g θ * Z ω) (fun _ => P) P' ∧
      P'.map (fun ω => deriv g θ * Z ω) =
        gaussianReal 0 (Real.toNNReal (deriv g θ ^ 2) * τ ^ 2) ∧
      (deriv g θ = 0 → P'.map (fun ω => deriv g θ * Z ω) = Measure.dirac 0) := by
  have hsq : Tendsto (fun n : ℕ => (√n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (√n)⁻¹) atTop fun _ => (0 : ℝ) :=
    tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => hsq)
  have h2 := (sdist_slutsky h h1 fun n => aemeasurable_const).2
  simp only [zero_mul] at h2
  have h3 := sdist_tendstoInMeasure_of_const h2
  have h4 : TendstoInMeasure P Y atTop fun _ => θ := by
    rw [tendstoInMeasure_iff_dist] at h3 ⊢
    intro ε hε
    refine (h3 ε hε).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)).ne'
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, inv_mul_cancel_left₀ hn0, Real.dist_eq, sub_zero]
  have hds : dslope g θ = fun y => if y = θ then deriv g θ else (g y - g θ) / (y - θ) := by
    funext y
    split_ifs with hy
    · rw [hy, dslope_same]
    · rw [dslope_of_ne _ hy, slope_def_field]
  have hdm : Measurable (dslope g θ) := by
    rw [hds]
    exact Measurable.ite (measurableSet_singleton θ) measurable_const
      ((hgm.sub_const _).div (measurable_id.sub_const _))
  have h5 := sdist_tendstoInMeasure_comp (continuousAt_dslope_same.2 hg) h4
  rw [dslope_same] at h5
  have h6 := (sdist_slutsky h h5 fun n => hdm.comp_aemeasurable (hY n)).2
  have hlaw : P'.map (fun ω => deriv g θ * Z ω) =
      gaussianReal 0 (Real.toNNReal (deriv g θ ^ 2) * τ ^ 2) := by
    have e : (fun ω => deriv g θ * Z ω) = (fun x => deriv g θ * x) ∘ Z := rfl
    rw [e, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) h.aemeasurable_limit, hZ,
      gaussianReal_map_const_mul, mul_zero]
    congr 2
    exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm
  refine ⟨?_, hlaw, fun h0 => ?_⟩
  · have e : (fun (n : ℕ) ω => √n * (g (Y n ω) - g θ)) =
        fun (n : ℕ) ω => dslope g θ (Y n ω) * (√n * (Y n ω - θ)) := by
      funext n ω
      have h7 := sub_smul_dslope g θ (Y n ω)
      rw [smul_eq_mul] at h7
      rw [← h7]
      ring
    rw [e]
    exact h6
  · rw [hlaw, h0]
    simp

section Sequence

variable {X : ℕ → Ω → ℝ}

theorem sdist_mean_ae (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL : MemLp (X 0) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => descMean fun i : Fin n => X i ω) atTop (𝓝 (P[X 0])) := by
  filter_upwards [strong_law_ae_real X (hL.integrable one_le_two)
    (fun a b hab => hind.indepFun hab) hid] with ω hω
  refine hω.congr fun n => ?_
  rw [descMean, Fin.sum_univ_eq_sum_range fun i => X i ω]

/-- For an i.i.d. sequence with a second moment, the sample variance tends to the variance
almost surely. -/
theorem sdist_sampleVar_ae (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL : MemLp (X 0) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => descSampleVar fun i : Fin n => X i ω) atTop
      (𝓝 (variance (X 0) P)) := by
  have hp : Measurable fun x : ℝ => x ^ 2 := by fun_prop
  have h1 := strong_law_ae_real (fun i ω => X i ω ^ 2) hL.integrable_sq
    (fun a b hab => (hind.indepFun hab).comp hp hp) fun i => (hid i).comp hp
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) / (n + -1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (-1)
  have hv : variance (X 0) P = 1 * (∫ ω, X 0 ω ^ 2 ∂P - (∫ ω, X 0 ω ∂P) ^ 2) := by
    rw [one_mul, variance_eq_sub hL]
    rfl
  filter_upwards [h1, sdist_mean_ae hind hid hL] with ω h3 h4
  rw [hv]
  refine (h2.mul (h3.sub (h4.pow 2))).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn3 : (n : ℝ) ≠ 0 := by linarith
  rw [descSampleVar, desc_variance_identity, Fin.sum_univ_eq_sum_range fun i => X i ω ^ 2,
    ← sub_eq_add_neg]
  field_simp

/-- Let `X_1, X_2, ...` be i.i.d. with the mean `μ` and the variance `σ²`, `0 < σ² < ∞`. Then
`√n (X̄_n - μ) / S_n` converges in distribution to `N(0, 1)`.

In Lean: `Z` is a variable with the law `N(0, 1)`. -/
@[book "cor:sdist-studentized-mean"]
theorem sdist_studentized_mean {Z : Ω' → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hL : MemLp (X 0) 2 P)
    (hv : 0 < variance (X 0) P) (hZm : AEMeasurable Z P')
    (hZ : P'.map Z = gaussianReal 0 1) :
    TendstoInDistribution (fun (n : ℕ) ω => √n * ((descMean fun i : Fin n => X i ω) - P[X 0]) /
      descSampleSd fun i : Fin n => X i ω) atTop Z (fun _ => P) P' := by
  set s := √(variance (X 0) P) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hv
  have hY : HasLaw (fun ω => s * Z ω) (gaussianReal 0 (variance (X 0) P).toNNReal) P' := by
    refine ⟨by fun_prop, ?_⟩
    have e : (fun ω => s * Z ω) = (fun x => s * x) ∘ Z := rfl
    rw [e, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZm, hZ,
      gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    refine NNReal.eq ?_
    rw [Real.coe_toNNReal _ hv.le]
    exact Real.sq_sqrt hv.le
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hL hind hid
  have hSm : ∀ n : ℕ, Measurable fun ω => (descSampleSd fun i : Fin n => X i ω)⁻¹ := by
    intro n
    have h1 : Continuous fun x : Fin n → ℝ => descSampleSd x := by
      unfold descSampleSd descSampleVar descMean
      fun_prop
    exact (h1.measurable.comp (Measurable.of_eval fun i => hX i)).inv
  have h2 : TendstoInMeasure P (fun (n : ℕ) ω => (descSampleSd fun i : Fin n => X i ω)⁻¹) atTop
      fun _ => s⁻¹ := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => (hSm n).aestronglyMeasurable) ?_
    filter_upwards [sdist_sampleVar_ae hind hid hL] with ω hω
    exact ((Real.continuous_sqrt.tendsto _).comp hω).inv₀ hs0.ne'
  have h3 := (sdist_slutsky hclt h2 fun n => (hSm n).aemeasurable).2
  simp only [inv_mul_cancel_left₀ hs0.ne'] at h3
  have e : (fun (n : ℕ) ω => √n * ((descMean fun i : Fin n => X i ω) - P[X 0]) /
      descSampleSd fun i : Fin n => X i ω) = fun (n : ℕ) ω =>
        (descSampleSd fun i : Fin n => X i ω)⁻¹ *
          ((√n)⁻¹ * (∑ k ∈ range n, X k ω - n * P[X 0])) := by
    funext n ω
    rw [div_eq_inv_mul]
    congr 1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hq : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
      rw [← Fin.sum_univ_eq_sum_range fun i => X i ω, ← descMean_mul, ← mul_sub, ← mul_assoc]
      congr 1
      rw [eq_inv_mul_iff_mul_eq₀ hq]
      exact Real.mul_self_sqrt hn0.le
  rw [e]
  exact h3

end Sequence

/-- Let `T_k ∼ t(k)`. Then `P(T_k ≤ x) → Φ(x)` for each real `x` as `k → ∞`. -/
@[book "cor:sdist-t-limit"]
theorem sdist_t_limit (x : ℝ) :
    Tendsto (fun k => sdistT k (Set.Iic x)) atTop (𝓝 (gaussianReal 0 1 (Set.Iic x))) := by
  set Q := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1 with hQ
  set X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i with hX
  have hXm : ∀ i, Measurable (X i) := fun i => measurable_pi_apply i
  have hind : iIndepFun X Q :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x)
      fun _ => measurable_id
  have hl : ∀ i, Q.map (X i) = gaussianReal 0 1 := fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i).map_eq
  have hid : ∀ i, IdentDistrib (X i) (X 0) Q Q := fun i =>
    ⟨(hXm i).aemeasurable, (hXm 0).aemeasurable, by rw [hl, hl]⟩
  have hL : MemLp (X 0) 2 Q := by
    have h1 : MemLp id 2 (Q.map (X 0)) := by
      rw [hl]
      exact memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hXm 0).aemeasurable).1 h1
  have hm0 : ∫ ω, X 0 ω ∂Q = 0 := by
    have h1 := integral_map (μ := Q) (hXm 0).aemeasurable (f := fun x : ℝ => x)
      measurable_id.aestronglyMeasurable
    rw [← h1, hl, integral_id_gaussianReal]
  have hv1 : variance (X 0) Q = 1 := by
    have h1 := variance_map (μ := Q) (X := fun x : ℝ => x) (Y := X 0) aemeasurable_id
      (hXm 0).aemeasurable
    rw [hl] at h1
    have h2 : variance (X 0) Q = variance (fun x : ℝ => x) (gaussianReal 0 1) := h1.symm
    rw [h2, variance_fun_id_gaussianReal]
    rfl
  have hZ : (gaussianReal 0 1).map (fun x : ℝ => x) = gaussianReal 0 1 := Measure.map_id
  have h := sdist_studentized_mean (P' := gaussianReal 0 1) (Z := fun x => x) hXm hind hid hL
    (by rw [hv1]; exact one_pos) aemeasurable_id hZ
  rw [hm0] at h
  have hna : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto
    (E := Set.Iic x) (by
      rw [frontier_Iic]
      change (gaussianReal 0 1).map (fun x : ℝ => x) {x} = 0
      rw [hZ, measure_singleton])
  change Tendsto (fun n : ℕ => Q.map (fun ω => √n * ((descMean fun i : Fin n => X i ω) - 0) /
    descSampleSd fun i : Fin n => X i ω) (Set.Iic x)) atTop
      (𝓝 ((gaussianReal 0 1).map (fun x : ℝ => x) (Set.Iic x))) at h1
  rw [hZ, ← tendsto_add_atTop_iff_nat 1] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have h2 := sdist_t_normal_sample (P := Q) (n := k + 1) (by omega) (σ := 1) (μ := 0)
    (X := fun i => X i) one_ne_zero ⟨fun i => hXm i, hind.precomp Fin.val_injective, fun i => by
      rw [hl, one_pow]⟩
  rw [Nat.add_sub_cancel] at h2
  rw [← h2]

end LargeSamples

end

end

end Math3.P2
