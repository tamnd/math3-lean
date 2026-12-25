/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Independence.Integration
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Math3.Core

/-!
# C5 Chapter 6: Model Selection and Cross-Validation

The statements of Chapter 6 of C5 Data Analysis. Randomness lives on a probability space
`(Ω, P)`. The rows are indexed by `Fin n`. For a fixed design the responses are
`y_i = f_i + ε_i`, where `f_i = f(x_i)` is a number and the noise `ε_i` is a random variable, and
a new response at the same design point is `y⁰_i = f_i + ε⁰_i`. A fit evaluated at the design
points is a family of random variables `ŷ_i`, and a linear smoother is `ŷ = S y` for a fixed
matrix `S`. The independence of the new noise from the training data is stated with `IndepFun`.

These statements are not stated here: `thm:msel-aic` and `thm:msel-bic-consistent`, which rest on
the asymptotic normality of the maximum likelihood estimator. Of the partial statements, the
optimism (`def:msel-optimism`) is defined through its mean only, and the leave-one-out fit of
`thm:msel-smoother-loocv` is given by its normal equations.
-/

namespace Math3.C5

open Finset MeasureTheory ProbabilityTheory Matrix Filter Topology

/-! ### Training error and test error -/

/-- The training error `err = (1/n) ∑ (y_i - f̂(x_i))²` of a fitted function `f̂` on the
training data `(x_i, y_i)`, with the squared loss. -/
@[book "def:msel-training-error"]
noncomputable def trainErrMsel {n : ℕ} {E : Type*} (y : Fin n → ℝ) (x : Fin n → E)
    (fhat : E → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, (y i - fhat (x i)) ^ 2

/-- The test error `Err_T = E[(Y⁰ - f̂(X⁰))² | T]` of a fitted function `f̂`, where the new pair
`(X⁰, Y⁰)` has the law `ρ`.

In Lean: the fitted function is held fixed, and the mean is the integral over the law `ρ` of the
new pair. This is the conditional mean given the training data when the new pair is independent
of them. -/
@[book "def:msel-test-error"]
noncomputable def testErrMsel {E : Type*} [MeasurableSpace E] (ρ : Measure (E × ℝ))
    (fhat : E → ℝ) : ℝ :=
  ∫ z, (z.2 - fhat z.1) ^ 2 ∂ρ

/-- The expected test error `Err = E Err_T`, the mean of the test error over the training sets.
The fitted function `f̂ ω` depends on the outcome `ω` that draws the training data. -/
@[book "def:msel-test-error"]
noncomputable def expTestErrMsel {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (ρ : Measure (E × ℝ)) (fhat : Ω → E → ℝ) : ℝ :=
  ∫ ω, testErrMsel ρ (fhat ω) ∂P

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### The bias-variance decomposition -/

/-- The second moment is the variance plus the square of the mean. -/
theorem integral_sq_msel {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    ∫ ω, Z ω ^ 2 ∂P = variance Z P + (∫ ω, Z ω ∂P) ^ 2 := by
  have h := variance_eq_sub hZ
  simp only [Pi.pow_apply] at h
  linarith

/-- The mean square of `m + ε - c` for a noise `ε` with the mean `0`. -/
theorem integral_sq_sub_msel {m : ℝ} {ε c : Ω → ℝ} (hε : MemLp ε 2 P) (hc : MemLp c 2 P)
    (hm : P[ε] = 0) :
    ∫ ω, (m + ε ω - c ω) ^ 2 ∂P = variance ε P - 2 * covariance (fun ω => m + ε ω) c P
      + variance c P + (m - ∫ ω, c ω ∂P) ^ 2 := by
  have ha : MemLp (fun ω => m + ε ω) 2 P := (memLp_const m).add hε
  have h1 : ∫ ω, (m + ε ω - c ω) ^ 2 ∂P
      = variance (fun ω => m + ε ω - c ω) P + (∫ ω, (m + ε ω - c ω) ∂P) ^ 2 :=
    integral_sq_msel (ha.sub hc)
  have hva : variance (fun ω => m + ε ω - c ω) P = variance (fun ω => m + ε ω) P
      - 2 * covariance (fun ω => m + ε ω) c P + variance c P :=
    variance_fun_sub ha hc
  have hva0 : variance (fun ω => m + ε ω) P = variance ε P :=
    variance_const_add hε.aestronglyMeasurable m
  have i1 : Integrable (fun ω => m + ε ω) P :=
    (integrable_const m).add (hε.integrable one_le_two)
  have e1 : ∫ ω, (m + ε ω - c ω) ∂P = ∫ ω, (m + ε ω) ∂P - ∫ ω, c ω ∂P :=
    integral_sub i1 (hc.integrable one_le_two)
  have e2 : ∫ ω, (m + ε ω) ∂P = ∫ _ω, m ∂P + ∫ ω, ε ω ∂P :=
    integral_add (integrable_const m) (hε.integrable one_le_two)
  have e3 : ∫ _ω, m ∂P = m := by simp
  have hE : ∫ ω, (m + ε ω - c ω) ∂P = m - ∫ ω, c ω ∂P := by
    rw [e1, e2, e3, hm, add_zero]
  rw [hE] at h1
  linarith

/-- **Bias-variance decomposition.** Let `Y⁰ = f(x₀) + ε⁰` be a new response at `x₀`, where
`ε⁰` has the mean `0` and the variance `σ²` and is independent of the training data, and let
`E f̂(x₀)² < ∞`. Then `E(Y⁰ - f̂(x₀))² = σ² + (f(x₀) - E f̂(x₀))² + Var f̂(x₀)`.

In Lean: `m = f(x₀)`, the new noise is `ε`, and the fit at `x₀` is the random variable `c`; the
independence from the training data is the independence of `ε` and `c`. -/
@[book "thm:msel-bias-variance"]
theorem bias_variance_msel {m σ2 : ℝ} {ε c : Ω → ℝ} (hε : MemLp ε 2 P) (hc : MemLp c 2 P)
    (hind : IndepFun ε c P) (hm : P[ε] = 0) (hv : variance ε P = σ2) :
    ∫ ω, (m + ε ω - c ω) ^ 2 ∂P = σ2 + (m - P[c]) ^ 2 + variance c P := by
  have ha : MemLp (fun ω => m + ε ω) 2 P := (memLp_const m).add hε
  have hind' : IndepFun (fun ω => m + ε ω) c P :=
    hind.comp (φ := fun x => m + x) (ψ := id) (by fun_prop) measurable_id
  have hcov : covariance (fun ω => m + ε ω) c P = 0 := hind'.covariance_eq_zero ha hc
  rw [integral_sq_sub_msel hε hc hm, hcov, hv]
  ring

/-- The mean and the variance of a weighted sum `∑_j w_j (f_j + ε_j)` of responses with
pairwise independent noise of the mean `0` and the variance `σ²`. -/
theorem linear_mean_var_msel {ι : Type*} (s : Finset ι) (w f : ι → ℝ) {ε : ι → Ω → ℝ}
    {σ2 : ℝ} (hε : ∀ j, MemLp (ε j) 2 P) (hm : ∀ j, P[ε j] = 0)
    (hv : ∀ j, variance (ε j) P = σ2) (hind : Pairwise fun i j => IndepFun (ε i) (ε j) P) :
    ∫ ω, ∑ j ∈ s, w j * (f j + ε j ω) ∂P = ∑ j ∈ s, w j * f j ∧
      variance (fun ω => ∑ j ∈ s, w j * (f j + ε j ω)) P = σ2 * ∑ j ∈ s, w j ^ 2 := by
  have hX : ∀ j ∈ s, MemLp (fun ω => w j * (f j + ε j ω)) 2 P :=
    fun j _ => ((memLp_const (f j)).add (hε j)).const_mul (w j)
  constructor
  · rw [integral_finsetSum s (fun j hj => (hX j hj).integrable one_le_two)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_add (integrable_const _) ((hε j).integrable one_le_two),
      hm j]
    simp
  · have e : (fun ω => ∑ j ∈ s, w j * (f j + ε j ω)) = ∑ j ∈ s, fun ω => w j * (f j + ε j ω) := by
      ext ω
      simp [Finset.sum_apply]
    rw [e, IndepFun.variance_sum hX ?_, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [variance_const_mul, variance_const_add (hε j).aestronglyMeasurable, hv j]
      ring
    · intro i _ j _ hij
      exact (hind hij).comp (φ := fun x => w i * (f i + x)) (ψ := fun x => w j * (f j + x))
        (by fun_prop) (by fun_prop)

/-- **Bias and variance of nearest neighbours.** For a fixed design and independent noise with
the variance `σ²`, the k-nearest neighbour fit at `x₀` has
`E f̂(x₀) - f(x₀) = (1/k) ∑_{j ∈ N_k(x₀)} f(x_j) - f(x₀)` and `Var f̂(x₀) = σ²/k`.

In Lean: the neighbour set `N_k(x₀)` is a set `N` of `k` rows, `f0 = f(x₀)`, and the fit is
`f̂(x₀) = (1/k) ∑_{j ∈ N} (f_j + ε_j)`. -/
@[book "prop:msel-knn-bias-variance"]
theorem knn_bias_variance_msel {n k : ℕ} (N : Finset (Fin n)) (hN : N.card = k) (hk : 0 < k)
    (f : Fin n → ℝ) (f0 : ℝ) {ε : Fin n → Ω → ℝ} {σ2 : ℝ} (hε : ∀ j, MemLp (ε j) 2 P)
    (hm : ∀ j, P[ε j] = 0) (hv : ∀ j, variance (ε j) P = σ2)
    (hind : Pairwise fun i j => IndepFun (ε i) (ε j) P) :
    (∫ ω, (k : ℝ)⁻¹ * ∑ j ∈ N, (f j + ε j ω) ∂P) - f0 = (k : ℝ)⁻¹ * ∑ j ∈ N, f j - f0 ∧
      variance (fun ω => (k : ℝ)⁻¹ * ∑ j ∈ N, (f j + ε j ω)) P = σ2 / k := by
  obtain ⟨h1, h2⟩ := linear_mean_var_msel N (fun _ => (k : ℝ)⁻¹) f hε hm hv hind
  have hk' : (k : ℝ) ≠ 0 := by positivity
  constructor
  · simp_rw [Finset.mul_sum]
    rw [h1]
  · simp_rw [Finset.mul_sum]
    rw [h2, Finset.sum_const, hN, nsmul_eq_mul]
    field_simp

/-! ### Optimism -/

/-- The mean of the in-sample error, `E Err_in = (1/n) ∑ E(y⁰_i - ŷ_i)²`. -/
@[book "def:msel-optimism"]
noncomputable def expInErrMsel {n : ℕ} (P : Measure Ω) (y0 yhat : Fin n → Ω → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, ∫ ω, (y0 i ω - yhat i ω) ^ 2 ∂P

/-- The expected optimism `ω = E op = E Err_in - E err` of the training error.

In Lean: the means over `y` are defined. The mean of the optimism is the difference of the means of
the in-sample error and of the training error.

Partial: The in-sample error `Err_in` and the optimism `op = Err_in - err` for a given `y` are left
out. Only their means over `y` are defined. -/
@[book "def:msel-optimism"]
noncomputable def expOptimismMsel {n : ℕ} (P : Measure Ω) (y y0 yhat : Fin n → Ω → ℝ) : ℝ :=
  expInErrMsel P y0 yhat - ∫ ω, trainErrMsel (fun i => y i ω) (fun i => i) (fun i => yhat i ω) ∂P

/-- One term of the optimism: the new error minus the training error at one row. -/
theorem optimism_term_msel {m σ2 : ℝ} {ε ε0 c : Ω → ℝ} (hε : MemLp ε 2 P)
    (hε0 : MemLp ε0 2 P) (hc : MemLp c 2 P) (hm : P[ε] = 0) (hm0 : P[ε0] = 0)
    (hv : variance ε P = σ2) (hv0 : variance ε0 P = σ2) (hind : IndepFun ε0 c P) :
    ∫ ω, (m + ε0 ω - c ω) ^ 2 ∂P - ∫ ω, (m + ε ω - c ω) ^ 2 ∂P
      = 2 * covariance c (fun ω => m + ε ω) P := by
  have ha : MemLp (fun ω => m + ε0 ω) 2 P := (memLp_const m).add hε0
  have hind' : IndepFun (fun ω => m + ε0 ω) c P :=
    hind.comp (φ := fun x => m + x) (ψ := id) (by fun_prop) measurable_id
  have hcov : covariance (fun ω => m + ε0 ω) c P = 0 := hind'.covariance_eq_zero ha hc
  rw [integral_sq_sub_msel hε0 hc hm0, integral_sq_sub_msel hε hc hm, hcov, hv, hv0,
    covariance_comm c]
  ring

/-- **The optimism is a covariance.** If each `ŷ_i` has a finite second moment, then
`ω = (2/n) ∑ Cov(ŷ_i, y_i)`.

In Lean: the responses are `y_i = f_i + ε_i` and the new responses are `y⁰_i = f_i + ε⁰_i`,
where `ε_i` and `ε⁰_i` have the mean `0` and the same variance `σ²`, and `ε⁰_i` is independent
of `ŷ_i`. -/
@[book "thm:msel-optimism"]
theorem optimism_msel {n : ℕ} {f : Fin n → ℝ} {ε ε0 yhat : Fin n → Ω → ℝ} {σ2 : ℝ}
    (hε : ∀ i, MemLp (ε i) 2 P) (hε0 : ∀ i, MemLp (ε0 i) 2 P)
    (hyhat : ∀ i, MemLp (yhat i) 2 P) (hm : ∀ i, P[ε i] = 0) (hm0 : ∀ i, P[ε0 i] = 0)
    (hv : ∀ i, variance (ε i) P = σ2) (hv0 : ∀ i, variance (ε0 i) P = σ2)
    (hind : ∀ i, IndepFun (ε0 i) (yhat i) P) :
    expOptimismMsel P (fun i ω => f i + ε i ω) (fun i ω => f i + ε0 i ω) yhat
      = 2 / n * ∑ i, covariance (yhat i) (fun ω => f i + ε i ω) P := by
  have hsq : ∀ i, Integrable (fun ω => (f i + ε i ω - yhat i ω) ^ 2) P := fun i =>
    (((memLp_const (f i)).add (hε i)).sub (hyhat i)).integrable_sq
  have htr : ∫ ω, trainErrMsel (fun i => f i + ε i ω) (fun i => i) (fun i => yhat i ω) ∂P
      = (n : ℝ)⁻¹ * ∑ i, ∫ ω, (f i + ε i ω - yhat i ω) ^ 2 ∂P := by
    simp only [trainErrMsel]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hsq i)]
  have hterm : ∀ i, ∫ ω, (f i + ε0 i ω - yhat i ω) ^ 2 ∂P - ∫ ω, (f i + ε i ω - yhat i ω) ^ 2 ∂P
      = 2 * covariance (yhat i) (fun ω => f i + ε i ω) P := fun i =>
    optimism_term_msel (hε i) (hε0 i) (hyhat i) (hm i) (hm0 i) (hv i) (hv0 i) (hind i)
  have hdef : expOptimismMsel P (fun i ω => f i + ε i ω) (fun i ω => f i + ε0 i ω) yhat
      = (n : ℝ)⁻¹ * ∑ i, ∫ ω, (f i + ε0 i ω - yhat i ω) ^ 2 ∂P
        - ∫ ω, trainErrMsel (fun i => f i + ε i ω) (fun i => i) (fun i => yhat i ω) ∂P := rfl
  rw [hdef, htr, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [hterm]
  rw [← Finset.mul_sum]
  ring

/-- The covariance of a linear smoother with the response at the same row. -/
theorem smoother_cov_msel {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) {f : Fin n → ℝ}
    {ε : Fin n → Ω → ℝ} {σ2 : ℝ} (hε : ∀ i, MemLp (ε i) 2 P)
    (hcov : ∀ i j, covariance (ε i) (ε j) P = if i = j then σ2 else 0) (i : Fin n) :
    covariance (fun ω => (S *ᵥ fun j => f j + ε j ω) i) (fun ω => f i + ε i ω) P
      = σ2 * S i i := by
  have hX : ∀ j ∈ (univ : Finset (Fin n)), MemLp (fun ω => S i j * (f j + ε j ω)) 2 P :=
    fun j _ => ((memLp_const (f j)).add (hε j)).const_mul (S i j)
  have hY : MemLp (fun ω => f i + ε i ω) 2 P := (memLp_const (f i)).add (hε i)
  have e : (fun ω => (S *ᵥ fun j => f j + ε j ω) i) = fun ω => ∑ j, S i j * (f j + ε j ω) := by
    ext ω
    simp only [mulVec, dotProduct]
  have h1 : covariance (fun ω => ∑ j, S i j * (f j + ε j ω)) (fun ω => f i + ε i ω) P
      = ∑ j, covariance (fun ω => S i j * (f j + ε j ω)) (fun ω => f i + ε i ω) P :=
    covariance_fun_sum_left' hX hY
  have h2 : ∀ j, covariance (fun ω => S i j * (f j + ε j ω)) (fun ω => f i + ε i ω) P
      = S i j * (if j = i then σ2 else 0) := by
    intro j
    rw [covariance_const_mul_left, covariance_const_add_left ((hε j).integrable one_le_two),
      covariance_const_add_right ((hε i).integrable one_le_two), hcov]
  rw [e, h1, Finset.sum_congr rfl (fun j _ => h2 j)]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- The fit of a linear smoother has finite second moments. -/
theorem smoother_memLp_msel {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) {f : Fin n → ℝ}
    {ε : Fin n → Ω → ℝ} (hε : ∀ i, MemLp (ε i) 2 P) (i : Fin n) :
    MemLp (fun ω => (S *ᵥ fun j => f j + ε j ω) i) 2 P :=
  memLp_finsetSum univ (fun j _ => ((memLp_const (f j)).add (hε j)).const_mul (S i j))

/-- **Optimism of a linear smoother.** If `ŷ = S y` with a fixed matrix `S`, then
`ω = 2σ² tr(S)/n`.

In Lean: the noise has the covariance `σ² I`, the new noise has the mean `0` and the variance
`σ²`, and each `ε⁰_i` is independent of the noise vector `ε`. -/
@[book "prop:msel-smoother-optimism"]
theorem smoother_optimism_msel {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) {f : Fin n → ℝ}
    {ε ε0 : Fin n → Ω → ℝ} {σ2 : ℝ} (hε : ∀ i, MemLp (ε i) 2 P) (hε0 : ∀ i, MemLp (ε0 i) 2 P)
    (hm : ∀ i, P[ε i] = 0) (hm0 : ∀ i, P[ε0 i] = 0)
    (hcov : ∀ i j, covariance (ε i) (ε j) P = if i = j then σ2 else 0)
    (hv0 : ∀ i, variance (ε0 i) P = σ2) (hind : ∀ i, IndepFun (ε0 i) (fun ω j => ε j ω) P) :
    expOptimismMsel P (fun i ω => f i + ε i ω) (fun i ω => f i + ε0 i ω)
      (fun i ω => (S *ᵥ fun j => f j + ε j ω) i) = 2 * σ2 * trace S / n := by
  have hv : ∀ i, variance (ε i) P = σ2 := fun i => by
    rw [← covariance_self (hε i).aemeasurable, hcov]
    simp
  have hind' : ∀ i, IndepFun (ε0 i) (fun ω => (S *ᵥ fun j => f j + ε j ω) i) P := fun i =>
    (hind i).comp (φ := id) (ψ := fun v : Fin n → ℝ => ∑ j, S i j * (f j + v j)) measurable_id
      (by fun_prop : Continuous fun v : Fin n → ℝ => ∑ j, S i j * (f j + v j)).measurable
  have h := optimism_msel (f := f) (yhat := fun i ω => (S *ᵥ fun j => f j + ε j ω) i) hε hε0
    (smoother_memLp_msel S hε) hm hm0 hv hv0 hind'
  rw [h]
  have hc : ∀ i, covariance (fun ω => (S *ᵥ fun j => f j + ε j ω) i) (fun ω => f i + ε i ω) P
      = σ2 * S i i := smoother_cov_msel S hε hcov
  simp only [hc, ← Finset.mul_sum, trace, diag_apply]
  ring

/-- Mallows's `Cp = err + 2σ̂² tr(S)/n` of a linear smoother `ŷ = S y`, where `σ̂²` estimates
`σ²`. -/
@[book "def:msel-cp"]
noncomputable def cpMsel {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) (s2 : ℝ) : ℝ :=
  trainErrMsel y (fun i => i) (S *ᵥ y) + 2 * s2 / n * trace S

/-- **Cp is unbiased.** If `ŷ = S y` with a fixed matrix `S` and `E σ̂² = σ²`, then
`E Cp = E Err_in`.

In Lean: the setting is that of `smoother_optimism_msel`, and `σ̂²` is an integrable random
variable with the mean `σ²`. -/
@[book "thm:msel-cp-unbiased"]
theorem cp_unbiased_msel {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) {f : Fin n → ℝ}
    {ε ε0 : Fin n → Ω → ℝ} {σ2 : ℝ} {s2 : Ω → ℝ} (hε : ∀ i, MemLp (ε i) 2 P)
    (hε0 : ∀ i, MemLp (ε0 i) 2 P) (hm : ∀ i, P[ε i] = 0) (hm0 : ∀ i, P[ε0 i] = 0)
    (hcov : ∀ i j, covariance (ε i) (ε j) P = if i = j then σ2 else 0)
    (hv0 : ∀ i, variance (ε0 i) P = σ2) (hind : ∀ i, IndepFun (ε0 i) (fun ω j => ε j ω) P)
    (hs2 : Integrable s2 P) (hEs2 : P[s2] = σ2) :
    ∫ ω, cpMsel S (fun i => f i + ε i ω) (s2 ω) ∂P
      = expInErrMsel P (fun i ω => f i + ε0 i ω) (fun i ω => (S *ᵥ fun j => f j + ε j ω) i) := by
  have hopt := smoother_optimism_msel S hε hε0 hm hm0 hcov hv0 hind (f := f)
  have hdef : expOptimismMsel P (fun i ω => f i + ε i ω) (fun i ω => f i + ε0 i ω)
      (fun i ω => (S *ᵥ fun j => f j + ε j ω) i)
      = expInErrMsel P (fun i ω => f i + ε0 i ω) (fun i ω => (S *ᵥ fun j => f j + ε j ω) i)
        - ∫ ω, trainErrMsel (fun i => f i + ε i ω) (fun i => i) (S *ᵥ fun j => f j + ε j ω) ∂P :=
    rfl
  have hint : Integrable (fun ω =>
      trainErrMsel (fun i => f i + ε i ω) (fun i => i) (S *ᵥ fun j => f j + ε j ω)) P := by
    have h : ∀ i ∈ (univ : Finset (Fin n)),
        Integrable (fun ω => (f i + ε i ω - (S *ᵥ fun j => f j + ε j ω) i) ^ 2) P :=
      fun i _ => (((memLp_const (f i)).add (hε i)).sub (smoother_memLp_msel S hε i)).integrable_sq
    exact (integrable_finsetSum univ h).const_mul _
  have e : ∫ ω, cpMsel S (fun i => f i + ε i ω) (s2 ω) ∂P = ∫ ω,
      (trainErrMsel (fun i => f i + ε i ω) (fun i => i) (S *ᵥ fun j => f j + ε j ω)
        + 2 / n * trace S * s2 ω) ∂P := by
    congr 1
    ext ω
    simp only [cpMsel]
    ring
  rw [e, integral_add hint (hs2.const_mul _), integral_const_mul, hEs2]
  linear_combination hdef - hopt

end Probability

/-! ### Information criteria -/

/-- The Akaike information criterion `AIC = -2ℓ(θ̂) + 2p` of a model with `p` parameters, the
log-likelihood `ℓ` and the estimate `θ̂`. -/
@[book "def:msel-aic"]
noncomputable def aicMsel {Θ : Type*} (ℓ : Θ → ℝ) (θhat : Θ) (p : ℕ) : ℝ :=
  -2 * ℓ θhat + 2 * p

/-- The Bayesian information criterion `BIC = -2ℓ(θ̂) + p log n` of a model with `p` parameters
fitted to `n` observations. -/
@[book "def:msel-bic"]
noncomputable def bicMsel {Θ : Type*} (ℓ : Θ → ℝ) (θhat : Θ) (p n : ℕ) : ℝ :=
  -2 * ℓ θhat + p * Real.log n

/-! ### Cross-validation -/

/-- The k-fold cross-validation error `CV = (1/n) ∑ L(y_i, f̂^{-κ(i)}(x_i))`.

In Lean: the fitting procedure `fit` maps the set of rows it uses to a fitted function, so
`f̂^{-j}` is `fit` of the rows outside the fold `j`. That the folds have nearly equal sizes is
the separate predicate `IsBalancedFoldsMsel`. -/
@[book "def:msel-kfold"]
noncomputable def kfoldCVMsel {n k : ℕ} {E : Type*} (L : ℝ → ℝ → ℝ)
    (fit : Finset (Fin n) → E → ℝ) (κ : Fin n → Fin k) (x : Fin n → E) (y : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, L (y i) (fit (univ.filter fun j => κ j ≠ κ i) (x i))

/-- The folds `κ` have nearly equal sizes: any two sizes differ by at most one. -/
@[book "def:msel-kfold"]
def IsBalancedFoldsMsel {n k : ℕ} (κ : Fin n → Fin k) : Prop :=
  ∀ a b, (univ.filter fun i => κ i = a).card ≤ (univ.filter fun i => κ i = b).card + 1

/-- The penalized least squares smoother `S = X A⁻¹ Xᵀ`, `A = XᵀX + λΩ`. -/
noncomputable def penSmootherMsel {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Ω : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  X * (Xᵀ * X + lam • Ω)⁻¹ * Xᵀ

/-- A symmetric matrix with a nonnegative quadratic form and a unit determinant has a positive
quadratic form at every nonzero vector. -/
theorem quad_pos_msel {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : Mᵀ = M)
    (hpsd : ∀ v, 0 ≤ v ⬝ᵥ M *ᵥ v) (hdet : IsUnit M.det) {v : Fin p → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ M *ᵥ v := by
  rcases (hpsd v).lt_or_eq with h | h
  · exact h
  exfalso
  have hsymm : ∀ u w : Fin p → ℝ, u ⬝ᵥ M *ᵥ w = w ⬝ᵥ M *ᵥ u := by
    intro u w
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  have hexp : ∀ (w : Fin p → ℝ) (t : ℝ), (v + t • w) ⬝ᵥ M *ᵥ (v + t • w)
      = v ⬝ᵥ M *ᵥ v + 2 * t * (w ⬝ᵥ M *ᵥ v) + t ^ 2 * (w ⬝ᵥ M *ᵥ w) := by
    intro w t
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [hsymm v w]
    ring
  have hzero : ∀ w, w ⬝ᵥ M *ᵥ v = 0 := by
    intro w
    have hb : 0 ≤ w ⬝ᵥ M *ᵥ w := hpsd w
    have h1 := hpsd (v + (-(w ⬝ᵥ M *ᵥ v) / (w ⬝ᵥ M *ᵥ w + 1)) • w)
    rw [hexp, ← h] at h1
    generalize w ⬝ᵥ M *ᵥ v = a at h1 ⊢
    generalize w ⬝ᵥ M *ᵥ w = b at h1 hb
    have hc : 0 < b + 1 := by linarith
    have e : 0 + 2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b
        = a ^ 2 * (-(b + 2)) / (b + 1) ^ 2 := by
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity), zero_mul] at h1
    have h4 : a ^ 2 = 0 := by nlinarith [sq_nonneg a]
    exact (pow_eq_zero_iff two_ne_zero).1 h4
  have hMv : M *ᵥ v = 0 := dotProduct_self_eq_zero.1 (hzero (M *ᵥ v))
  apply hv
  calc v = M⁻¹ *ᵥ (M *ᵥ v) := by rw [mulVec_mulVec, nonsing_inv_mul M hdet, one_mulVec]
    _ = 0 := by rw [hMv, mulVec_zero]

/-- **The leave-one-out shortcut for a quadratic penalty.** Let `A = XᵀX + λΩ` be invertible,
and for each `i` let `A_{-i} = A - x_i x_iᵀ` be invertible. Let `b̂_{-i}` minimize
`Q(b) = ∑ (y_i - x_iᵀ b)² + λ bᵀ Ω b` without the term of row `i`, and let
`ŷ_{-i} = x_iᵀ b̂_{-i}`. Then `S_ii < 1` and `y_i - ŷ_{-i} = (y_i - ŷ_i)/(1 - S_ii)`, where
`S = X A⁻¹ Xᵀ` and `ŷ = S y`.

In Lean: `b̂_{-i}` is given by its normal equations `A_{-i} b = Xᵀ y - y_i x_i`. Since `A_{-i}`
is positive definite, these characterize the minimizer. The penalty matrix `Ω` is symmetric with
a nonnegative quadratic form, and `λ ≥ 0`.

Partial: That the minimizer `b̂_{-i}` satisfies these normal equations is left out. -/
@[book "thm:msel-smoother-loocv"]
theorem loocv_shortcut_msel {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Ω : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (y : Fin n → ℝ) (i : Fin n) (b : Fin p → ℝ)
    (hΩ : Ωᵀ = Ω) (hΩpsd : ∀ v, 0 ≤ v ⬝ᵥ Ω *ᵥ v) (hlam : 0 ≤ lam)
    (hA : IsUnit (Xᵀ * X + lam • Ω).det)
    (hAi : IsUnit (Xᵀ * X + lam • Ω - vecMulVec (X i) (X i)).det)
    (hb : (Xᵀ * X + lam • Ω - vecMulVec (X i) (X i)) *ᵥ b = Xᵀ *ᵥ y - y i • X i) :
    penSmootherMsel X Ω lam i i < 1 ∧ y i - X i ⬝ᵥ b
      = (y i - (penSmootherMsel X Ω lam *ᵥ y) i) / (1 - penSmootherMsel X Ω lam i i) := by
  set A := Xᵀ * X + lam • Ω with hAdef
  set x := X i with hxdef
  have hvv : ∀ w, vecMulVec x x *ᵥ w = (x ⬝ᵥ w) • x := by
    intro w
    ext k
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hS : ∀ v, (penSmootherMsel X Ω lam *ᵥ v) i = x ⬝ᵥ (A⁻¹ *ᵥ (Xᵀ *ᵥ v)) := by
    intro v
    simp only [penSmootherMsel, ← mulVec_mulVec]
    rfl
  have hSii : penSmootherMsel X Ω lam i i = x ⬝ᵥ (A⁻¹ *ᵥ x) := by
    rw [dotProduct_mulVec]
    rfl
  have hAb : A *ᵥ b = Xᵀ *ᵥ y + (x ⬝ᵥ b - y i) • x := by
    have h : A = (A - vecMulVec x x) + vecMulVec x x := (sub_add_cancel _ _).symm
    rw [h, add_mulVec, hb, hvv]
    ext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hb' : b = A⁻¹ *ᵥ (Xᵀ *ᵥ y) + (x ⬝ᵥ b - y i) • (A⁻¹ *ᵥ x) := by
    calc b = A⁻¹ *ᵥ (A *ᵥ b) := by rw [mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]
      _ = _ := by rw [hAb, mulVec_add, mulVec_smul]
  have ht : x ⬝ᵥ b = (penSmootherMsel X Ω lam *ᵥ y) i
      + (x ⬝ᵥ b - y i) * penSmootherMsel X Ω lam i i := by
    rw [hS, hSii]
    conv_lhs => rw [hb']
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hsym : (A - vecMulVec x x)ᵀ = A - vecMulVec x x := by
    rw [transpose_sub, transpose_vecMulVec, hAdef, transpose_add, transpose_smul, transpose_mul,
      transpose_transpose, hΩ]
  have hpsd : ∀ v, 0 ≤ v ⬝ᵥ (A - vecMulVec x x) *ᵥ v := by
    intro v
    have e1 : v ⬝ᵥ A *ᵥ v = (X *ᵥ v) ⬝ᵥ (X *ᵥ v) + lam * (v ⬝ᵥ Ω *ᵥ v) := by
      rw [hAdef, add_mulVec, ← mulVec_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, dotProduct_mulVec v Xᵀ, vecMul_transpose]
    have e2 : v ⬝ᵥ vecMulVec x x *ᵥ v = (X *ᵥ v) i * (X *ᵥ v) i := by
      rw [hvv, dotProduct_smul, smul_eq_mul, dotProduct_comm v x]
      rfl
    have e3 : (X *ᵥ v) i * (X *ᵥ v) i ≤ (X *ᵥ v) ⬝ᵥ (X *ᵥ v) :=
      Finset.single_le_sum (f := fun j => (X *ᵥ v) j * (X *ᵥ v) j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [sub_mulVec, dotProduct_sub, e1, e2]
    nlinarith [mul_nonneg hlam (hΩpsd v)]
  have hs : penSmootherMsel X Ω lam i i < 1 := by
    rw [hSii]
    have hAu : A *ᵥ (A⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv A hA, one_mulVec]
    have hAiu : (A - vecMulVec x x) *ᵥ (A⁻¹ *ᵥ x) = (1 - x ⬝ᵥ (A⁻¹ *ᵥ x)) • x := by
      rw [sub_mulVec, hAu, hvv, sub_smul, one_smul]
    by_cases hu0 : A⁻¹ *ᵥ x = 0
    · rw [hu0, dotProduct_zero]
      exact zero_lt_one
    have hpos := quad_pos_msel hsym hpsd hAi hu0
    rw [hAiu, dotProduct_smul, smul_eq_mul, dotProduct_comm (A⁻¹ *ᵥ x) x] at hpos
    nlinarith [sq_nonneg (x ⬝ᵥ (A⁻¹ *ᵥ x))]
  refine ⟨hs, ?_⟩
  rw [eq_div_iff (sub_pos.2 hs).ne']
  linear_combination (-1 : ℝ) * ht

/-- The generalized cross-validation error `GCV = (1/n) ∑ ((y_i - ŷ_i)/(1 - tr(S)/n))²` of a
linear smoother `ŷ = S y`.

In Lean: the formula is defined for every `S`; the condition `tr S < n` of the book makes the
denominator positive. -/
@[book "def:msel-gcv"]
noncomputable def gcvMsel {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, ((y i - (S *ᵥ y) i) / (1 - trace S / n)) ^ 2

/-! ### The bootstrap -/

/-- The number of bootstrap samples `ω : Fin n → Fin n` that contain the row `i`. -/
theorem boot_count_msel (n : ℕ) (i : Fin n) :
    (univ.filter fun ω : Fin n → Fin n => ∃ t, ω t = i).card + (n - 1) ^ n = n ^ n := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Fin n)))
    (fun ω => ∃ t, ω t = i)
  have h2 : (univ.filter fun ω : Fin n → Fin n => ¬ ∃ t, ω t = i)
      = Fintype.piFinset fun _ => univ.erase i := by
    ext ω
    simp [Fintype.mem_piFinset]
  rw [h2, Fintype.card_piFinset] at h
  simpa [Finset.card_erase_of_mem] using h

/-- The total number of distinct rows over all bootstrap samples. -/
theorem boot_distinct_count_msel (n : ℕ) :
    ∑ ω : Fin n → Fin n, (univ.image ω).card
      = ∑ i : Fin n, (univ.filter fun ω : Fin n → Fin n => ∃ t, ω t = i).card := by
  have h : ∀ ω : Fin n → Fin n, (univ.image ω).card = ∑ i, if ∃ t, ω t = i then 1 else 0 := by
    intro ω
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp
  simp_rw [h, Finset.card_filter]
  exact Finset.sum_comm

/-- **Rows in a bootstrap sample**, first part. In a bootstrap sample of size `n`, a given row
appears with the probability `1 - (1 - 1/n)^n`.

In Lean: a bootstrap sample is a map `ω : Fin n → Fin n`, all `n^n` of them equally likely, and
the probability is the fraction of the samples that contain the row `i`. -/
@[book "prop:msel-bootstrap-distinct"]
theorem bootstrap_appear_msel {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ((univ.filter fun ω : Fin n → Fin n => ∃ t, ω t = i).card : ℝ)
      / Fintype.card (Fin n → Fin n) = 1 - (1 - 1 / n) ^ n := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (boot_count_msel n i)
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (Nat.succ_le_of_lt hn),
    Nat.cast_one] at h
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    show ((univ.filter fun ω : Fin n → Fin n => ∃ t, ω t = i).card : ℝ)
      = (n : ℝ) ^ n - ((n : ℝ) - 1) ^ n by linarith,
    show (1 : ℝ) - 1 / n = ((n : ℝ) - 1) / n by field_simp, div_pow]
  field_simp

/-- **Rows in a bootstrap sample**, second part. The expected fraction of distinct rows in a
bootstrap sample of size `n` is `1 - (1 - 1/n)^n`. -/
@[book "prop:msel-bootstrap-distinct"]
theorem bootstrap_distinct_msel {n : ℕ} (hn : 0 < n) :
    (∑ ω : Fin n → Fin n, ((univ.image ω).card : ℝ) / n) / Fintype.card (Fin n → Fin n)
      = 1 - (1 - 1 / n) ^ n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hc : ∀ i : Fin n, ((univ.filter fun ω : Fin n → Fin n => ∃ t, ω t = i).card : ℝ)
      = (n : ℝ) ^ n - ((n : ℝ) - 1) ^ n := by
    intro i
    have h := congrArg (Nat.cast : ℕ → ℝ) (boot_count_msel n i)
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (Nat.succ_le_of_lt hn),
      Nat.cast_one] at h
    linarith
  have hsum : ∑ ω : Fin n → Fin n, ((univ.image ω).card : ℝ)
      = n * ((n : ℝ) ^ n - ((n : ℝ) - 1) ^ n) := by
    rw [← Nat.cast_sum, boot_distinct_count_msel, Nat.cast_sum]
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_div, hsum, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    show (1 : ℝ) - 1 / n = ((n : ℝ) - 1) / n by field_simp, div_pow]
  field_simp

/-- **Rows in a bootstrap sample**, third part. The fraction `1 - (1 - 1/n)^n` tends to
`1 - 1/e` as `n → ∞`. -/
@[book "prop:msel-bootstrap-distinct"]
theorem bootstrap_limit_msel :
    Tendsto (fun n : ℕ => 1 - (1 - 1 / (n : ℝ)) ^ n) atTop (𝓝 (1 - Real.exp (-1))) := by
  refine ((Real.tendsto_one_add_div_pow_exp (-1)).const_sub 1).congr fun n => ?_
  ring

end Math3.C5
