/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Gaussian.Real
import Math3.P2.Ch02SamplingLaws

/-!
# P2 Chapter 10: least squares regression

This module states and proves results of Chapter 10 of the volume P2.

* The linear regression model, normal errors, and the design matrix.
* The least squares estimator: the formula `(XᵀX)⁻¹XᵀY`, the unique minimum, and the
  normal equations.
* The hat matrix, the fitted values and the residuals, and the properties of the hat matrix.
* The mean and the covariance of the least squares estimator, and the mean of the residual sum
  of squares.
* Hat values and their bounds, Cook's distance, and the decomposition of the sums of squares.
* The ridge estimator and leave-one-out cross-validation.
* Inference in the normal linear model, and the intervals for the mean response and for a new
  response.
* The formulas for deleting one observation, and the shortcut for leave-one-out cross-validation.
* The formulas of simple regression, and variance inflation.
* Ridge regression in singular coordinates, and its mean squared error.

Not stated here: the covariance of the residuals, the equality `R² = r²` for a line, and the minimum
property of the ridge estimator.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P2

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Finset

variable {n p : ℕ}

/-! ### The model -/

/-- The error vector `ε = y - X β` of a response vector `y`. -/
def olsErr (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  y - X *ᵥ β

/-- Let `X` be a known `n × p` matrix of rank `p`, with `p < n`. The **linear regression model**
says that the random vector `Y` of `ℝ^n` satisfies `Y = X β + ε`, `E ε = 0`, `Cov ε = σ² I_n`,
where `β ∈ ℝ^p` and `σ² > 0` are unknown parameters. The model has normal errors when in
addition `ε ∼ N_n(0, σ² I_n)`.

In Lean: `OlsLinearModel P X Y β σ2` says this for the parameters `β` and `σ2` under `P`, with
`ε = Y - X β`. The errors are square integrable, and `Cov ε = σ² I_n` reads `E (ε_i ε_j) = σ²`
for `i = j` and `0` for `i ≠ j`. -/
@[book "def:ols-linear-model"]
structure OlsLinearModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Ω → Fin n → ℝ) (β : Fin p → ℝ) (σ2 : ℝ) : Prop where
  rank_eq : X.rank = p
  lt : p < n
  pos : 0 < σ2
  memLp : ∀ i, MemLp (fun ω => olsErr X β (Y ω) i) 2 P
  mean_zero : ∀ i, ∫ ω, olsErr X β (Y ω) i ∂P = 0
  cov : ∀ i j, ∫ ω, olsErr X β (Y ω) i * olsErr X β (Y ω) j ∂P = if i = j then σ2 else 0

/-- The model has **normal errors** when `ε ∼ N_n(0, σ² I_n)`. -/
@[book "def:ols-linear-model"]
def OlsNormalErrors {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Ω → Fin n → ℝ) (β : Fin p → ℝ) (σ2 : ℝ) : Prop :=
  SdistIsMvn P (fun ω => olsErr X β (Y ω)) 0 (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- The matrix `X` of the model is the **design matrix**. Its columns are the regressors, and its
rows `x_1ᵀ, ..., x_nᵀ` describe the `n` observations. A column of ones is the intercept column,
and its coefficient is the intercept.

In Lean: the row `x_iᵀ` is `X i`, and `OlsHasIntercept X` says that some column of `X` is a
column of ones. -/
@[book "def:ols-design-matrix"]
def OlsHasIntercept (X : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∃ j, ∀ i, X i j = 1

/-- The design matrix of simple regression, with the rows `(1, x_i)`. -/
@[book "def:ols-design-matrix"]
def olsSimpleDesign (x : Fin n → ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun i => ![1, x i]

/-! ### The least squares estimator -/

/-- The sum of squares `S(b) = ‖Y - X b‖² = ∑ (Y_i - x_iᵀ b)²`.

In Lean: `‖v‖²` is the dot product `v ⬝ᵥ v`. -/
@[book "def:ols-estimator"]
def olsS (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (b : Fin p → ℝ) : ℝ :=
  (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b)

/-- In the model, the **least squares estimator** of `β` is the vector `β̂` that minimizes
`S(b) = ‖Y - X b‖² = ∑ (Y_i - x_iᵀ b)²` over `b ∈ ℝ^p`.

In Lean: `IsOlsEstimate X y b` says that `b` minimizes `S` for the data `y`. -/
@[book "def:ols-estimator"]
def IsOlsEstimate (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (b : Fin p → ℝ) : Prop :=
  ∀ c, olsS X y b ≤ olsS X y c

/-- The vector `β̂ = (XᵀX)⁻¹XᵀY`. -/
def olsBeta (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)

variable {X : Matrix (Fin n) (Fin p) ℝ}

/-- If `X` has rank `p`, then `XᵀX` is invertible. -/
theorem ols_isUnit (hX : X.rank = p) : IsUnit (Xᵀ * X).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit,
    mulVec_surjective_iff_rank_eq_card, rank_transpose_mul_self, hX, Fintype.card_fin]

/-- The normal equations `Xᵀ(Y - X β̂) = 0`. -/
theorem ols_normal_eq (hu : IsUnit (Xᵀ * X).det) (y : Fin n → ℝ) :
    Xᵀ *ᵥ (y - X *ᵥ olsBeta X y) = 0 := by
  have key : Xᵀ * (X * ((Xᵀ * X)⁻¹ * Xᵀ)) = Xᵀ := by
    rw [← Matrix.mul_assoc Xᵀ X, ← Matrix.mul_assoc (Xᵀ * X), mul_nonsing_inv _ hu,
      Matrix.one_mul]
  rw [mulVec_sub]
  simp only [olsBeta, mulVec_mulVec]
  rw [key, sub_self]

/-- The residual `Y - X β̂` is orthogonal to the column space of `X`. -/
theorem ols_resid_orth (hu : IsUnit (Xᵀ * X).det) (y : Fin n → ℝ) (c : Fin p → ℝ) :
    (y - X *ᵥ olsBeta X y) ⬝ᵥ (X *ᵥ c) = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, ols_normal_eq hu, zero_dotProduct]

/-- The split `S(b) = S(β̂) + ‖X (b - β̂)‖²`. -/
theorem ols_s_split (hu : IsUnit (Xᵀ * X).det) (y : Fin n → ℝ) (b : Fin p → ℝ) :
    olsS X y b = olsS X y (olsBeta X y) +
      (X *ᵥ (b - olsBeta X y)) ⬝ᵥ (X *ᵥ (b - olsBeta X y)) := by
  have h : y - X *ᵥ b = (y - X *ᵥ olsBeta X y) - X *ᵥ (b - olsBeta X y) := by
    rw [mulVec_sub]
    abel
  have h0 := ols_resid_orth hu y (b - olsBeta X y)
  rw [olsS, olsS, h]
  generalize y - X *ᵥ olsBeta X y = r at h0 ⊢
  generalize X *ᵥ (b - olsBeta X y) = u at h0 ⊢
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm u r, h0]
  ring

/-- Let `X` be an `n × p` matrix of rank `p`. For each `Y`, the function `S` has exactly one
minimum, at `β̂ = (XᵀX)⁻¹XᵀY`. The vector `X β̂` is the orthogonal projection of `Y` onto the
column space `C(X)`, and `Xᵀ(Y - X β̂) = 0`.

In Lean: the projection is stated as the orthogonality of `Y - X β̂` to each vector `X c`. -/
@[book "thm:ols-estimator-formula"]
theorem ols_estimator_formula (hX : X.rank = p) (y : Fin n → ℝ) :
    IsOlsEstimate X y (olsBeta X y) ∧ (∀ b, IsOlsEstimate X y b → b = olsBeta X y) ∧
      (∀ c, (y - X *ᵥ olsBeta X y) ⬝ᵥ (X *ᵥ c) = 0) ∧
      Xᵀ *ᵥ (y - X *ᵥ olsBeta X y) = 0 := by
  have hu := ols_isUnit hX
  have hsq : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ v := fun v =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  refine ⟨fun c => ?_, fun b hb => ?_, ols_resid_orth hu y, ols_normal_eq hu y⟩
  · rw [ols_s_split hu y c]
    linarith [hsq (X *ᵥ (c - olsBeta X y))]
  · have h1 := hb (olsBeta X y)
    rw [ols_s_split hu y b] at h1
    have h2 : (X *ᵥ (b - olsBeta X y)) ⬝ᵥ (X *ᵥ (b - olsBeta X y)) = 0 :=
      le_antisymm (by linarith) (hsq _)
    rw [dotProduct_self_eq_zero] at h2
    have h3 : b - olsBeta X y = 0 := by
      calc b - olsBeta X y = ((Xᵀ * X)⁻¹ * (Xᵀ * X)) *ᵥ (b - olsBeta X y) := by
            rw [nonsing_inv_mul _ hu, one_mulVec]
        _ = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ (b - olsBeta X y))) := by
            simp only [mulVec_mulVec]
        _ = 0 := by rw [h2, mulVec_zero, mulVec_zero]
    exact sub_eq_zero.1 h3

/-! ### The hat matrix -/

/-- The **hat matrix** of a design matrix `X` of rank `p` is the `n × n` matrix
`H = X(XᵀX)⁻¹Xᵀ`. -/
@[book "def:ols-hat-matrix"]
def olsHat (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  X * (Xᵀ * X)⁻¹ * Xᵀ

/-- The **fitted values** are the entries of `Ŷ = X β̂ = H Y`. -/
@[book "def:ols-fitted-residual"]
def olsFitted (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  X *ᵥ olsBeta X y

/-- The residuals are the entries of `e = Y - Ŷ = (I - H) Y`. -/
@[book "def:ols-fitted-residual"]
def olsResid (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  y - olsFitted X y

/-- The fitted values are the entries of `Ŷ = X β̂ = H Y`. The residuals are the entries of
`e = Y - Ŷ = (I - H) Y`. The residual sum of squares is `RSS = ‖e‖² = ∑ e_i²`. -/
@[book "def:ols-fitted-residual"]
def olsRss (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  olsResid X y ⬝ᵥ olsResid X y

/-- `X β̂ = H Y`. -/
theorem ols_fitted_eq (y : Fin n → ℝ) : olsFitted X y = olsHat X *ᵥ y := by
  simp only [olsFitted, olsBeta, olsHat, mulVec_mulVec, Matrix.mul_assoc]

theorem ols_hat_transpose : (olsHat X)ᵀ = olsHat X := by
  simp only [olsHat, transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]

theorem ols_hat_mul_self (hu : IsUnit (Xᵀ * X).det) : olsHat X * olsHat X = olsHat X := by
  simp only [olsHat, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Xᵀ X, ← Matrix.mul_assoc (Xᵀ * X)⁻¹ (Xᵀ * X), nonsing_inv_mul _ hu,
    Matrix.one_mul]

theorem ols_hat_mul_X (hu : IsUnit (Xᵀ * X).det) : olsHat X * X = X := by
  simp only [olsHat, Matrix.mul_assoc]
  rw [nonsing_inv_mul _ hu, Matrix.mul_one]

theorem ols_hat_trace (hu : IsUnit (Xᵀ * X).det) : trace (olsHat X) = p := by
  rw [olsHat, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul _ hu,
    trace_one, Fintype.card_fin]

theorem ols_trace_resid (hu : IsUnit (Xᵀ * X).det) :
    trace (1 - olsHat X) = (n : ℝ) - p := by
  rw [trace_sub, trace_one, Fintype.card_fin, ols_hat_trace hu]

theorem ols_resid_sum (hu : IsUnit (Xᵀ * X).det) (y : Fin n → ℝ) (hI : OlsHasIntercept X) :
    ∑ i, olsResid X y i = 0 := by
  obtain ⟨j, hj⟩ := hI
  have h : (Xᵀ *ᵥ olsResid X y) j = ∑ i, olsResid X y i := by
    simp only [mulVec, dotProduct, transpose_apply, hj, one_mul]
  rw [← h]
  exact congrFun (ols_normal_eq hu y) j

theorem ols_fitted_resid (hu : IsUnit (Xᵀ * X).det) (y : Fin n → ℝ) :
    olsFitted X y ⬝ᵥ olsResid X y = 0 := by
  rw [dotProduct_comm]
  exact ols_resid_orth hu y (olsBeta X y)

/-- Let `X` be an `n × p` matrix of rank `p`, and let `H` be its hat matrix. Then

1. `Hᵀ = H` and `H² = H`;
2. `H X = X` and `(I - H) X = 0`;
3. `tr H = p` and `tr (I - H) = n - p`;
4. `Xᵀ e = 0` and `Ŷᵀ e = 0`; if `X` has an intercept column, the residuals add up to 0. -/
@[book "prop:ols-hat-properties"]
theorem ols_hat_properties (hX : X.rank = p) (y : Fin n → ℝ) :
    (olsHat X)ᵀ = olsHat X ∧ olsHat X * olsHat X = olsHat X ∧
      olsHat X * X = X ∧ (1 - olsHat X) * X = 0 ∧
      trace (olsHat X) = p ∧ trace (1 - olsHat X) = (n : ℝ) - p ∧
      Xᵀ *ᵥ olsResid X y = 0 ∧ olsFitted X y ⬝ᵥ olsResid X y = 0 ∧
      (OlsHasIntercept X → ∑ i, olsResid X y i = 0) := by
  have hu := ols_isUnit hX
  refine ⟨ols_hat_transpose, ols_hat_mul_self hu, ols_hat_mul_X hu, ?_, ols_hat_trace hu,
    ols_trace_resid hu, ols_normal_eq hu y, ols_fitted_resid hu y, ols_resid_sum hu y⟩
  rw [Matrix.sub_mul, Matrix.one_mul, ols_hat_mul_X hu, sub_self]

/-! ### Moments -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Fin n → ℝ} {β : Fin p → ℝ}
  {σ2 : ℝ}

/-- `β̂ = β + (XᵀX)⁻¹Xᵀ ε`. -/
theorem ols_beta_eq (hu : IsUnit (Xᵀ * X).det) (y : Fin n → ℝ) (β : Fin p → ℝ) :
    olsBeta X y = β + ((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ olsErr X β y := by
  have hLX : (Xᵀ * X)⁻¹ * Xᵀ * X = 1 := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hu]
  simp only [olsBeta, olsErr, mulVec_sub, mulVec_mulVec]
  rw [hLX, one_mulVec]
  abel

theorem ols_err_integrable [IsFiniteMeasure P] (h : OlsLinearModel P X Y β σ2) (i : Fin n) :
    Integrable (fun ω => olsErr X β (Y ω) i) P :=
  (h.memLp i).integrable one_le_two

theorem ols_dot_err_integrable [IsFiniteMeasure P] (h : OlsLinearModel P X Y β σ2)
    (v : Fin n → ℝ) : Integrable (fun ω => v ⬝ᵥ olsErr X β (Y ω)) P := by
  simp only [dotProduct]
  exact integrable_finsetSum _ fun i _ => (ols_err_integrable h i).const_mul (v i)

theorem ols_dot_err_mean [IsFiniteMeasure P] (h : OlsLinearModel P X Y β σ2)
    (v : Fin n → ℝ) : ∫ ω, v ⬝ᵥ olsErr X β (Y ω) ∂P = 0 := by
  simp only [dotProduct]
  rw [integral_finsetSum _ fun i _ => (ols_err_integrable h i).const_mul (v i)]
  simp only [integral_const_mul, h.mean_zero, mul_zero, sum_const_zero]

theorem ols_dot_err_expand (u v e : Fin n → ℝ) :
    (u ⬝ᵥ e) * (v ⬝ᵥ e) = ∑ a, ∑ b, u a * v b * (e a * e b) := by
  simp only [dotProduct, sum_mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem ols_dot_err_cross (h : OlsLinearModel P X Y β σ2) (u v : Fin n → ℝ) :
    Integrable (fun ω => (u ⬝ᵥ olsErr X β (Y ω)) * (v ⬝ᵥ olsErr X β (Y ω))) P ∧
      ∫ ω, (u ⬝ᵥ olsErr X β (Y ω)) * (v ⬝ᵥ olsErr X β (Y ω)) ∂P = σ2 * (u ⬝ᵥ v) := by
  have hi : ∀ a b, Integrable
      (fun ω => u a * v b * (olsErr X β (Y ω) a * olsErr X β (Y ω) b)) P :=
    fun a b => ((h.memLp a).integrable_mul (h.memLp b)).const_mul _
  have inner : ∀ a, ∫ ω, ∑ b, u a * v b * (olsErr X β (Y ω) a * olsErr X β (Y ω) b) ∂P =
      u a * v a * σ2 := by
    intro a
    rw [integral_finsetSum _ fun b _ => hi a b]
    simp only [integral_const_mul, h.cov, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  simp only [ols_dot_err_expand u v]
  refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b, ?_⟩
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  simp only [inner, dotProduct, mul_sum]
  exact sum_congr rfl fun a _ => by ring

/-- In the model, `E β̂ = β` and `Cov β̂ = σ² (XᵀX)⁻¹`. Moreover `E e = 0` and
`Cov e = σ²(I - H)`, so `Var e_i = σ²(1 - h_ii)`, where `h_ii` is the entry `(i, i)` of `H`.

In Lean: the first sentence, entry by entry.

Partial: The mean and the covariance of the residuals, `E e = 0` and `Cov e = σ²(I - H)`, are left
out. -/
@[book "thm:ols-moments"]
theorem ols_moments [IsProbabilityMeasure P] (h : OlsLinearModel P X Y β σ2) (j k : Fin p) :
    ∫ ω, olsBeta X (Y ω) j ∂P = β j ∧
      ∫ ω, (olsBeta X (Y ω) j - β j) * (olsBeta X (Y ω) k - β k) ∂P =
        σ2 * (Xᵀ * X)⁻¹ j k := by
  have hu := ols_isUnit h.rank_eq
  have hb : ∀ ω j, olsBeta X (Y ω) j = β j + ((Xᵀ * X)⁻¹ * Xᵀ) j ⬝ᵥ olsErr X β (Y ω) := by
    intro ω j
    rw [ols_beta_eq hu (Y ω) β]
    rfl
  have hLL : ((Xᵀ * X)⁻¹ * Xᵀ) * ((Xᵀ * X)⁻¹ * Xᵀ)ᵀ = (Xᵀ * X)⁻¹ := by
    simp only [transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Xᵀ X, ← Matrix.mul_assoc (Xᵀ * X)⁻¹ (Xᵀ * X), nonsing_inv_mul _ hu,
      Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · simp only [hb]
    rw [integral_add (integrable_const _) (ols_dot_err_integrable h _), integral_const,
      ols_dot_err_mean h, probReal_univ, one_smul, add_zero]
  · simp only [hb, add_sub_cancel_left]
    rw [(ols_dot_err_cross h _ _).2, ← congrFun (congrFun hLL j) k]
    rfl

/-- The sample variance `s² = RSS / (n - p)`. -/
def olsS2 (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  olsRss X y / ((n : ℝ) - p)

/-- In the model, `E RSS = (n - p) σ²`. So `s² = RSS / (n - p)` is an unbiased estimator of
`σ²`. -/
@[book "prop:ols-rss-expectation"]
theorem ols_rss_expectation [IsProbabilityMeasure P] (h : OlsLinearModel P X Y β σ2) :
    ∫ ω, olsRss X (Y ω) ∂P = ((n : ℝ) - p) * σ2 ∧ ∫ ω, olsS2 X (Y ω) ∂P = σ2 := by
  have hu := ols_isUnit h.rank_eq
  have hMX : (1 - olsHat X) * X = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, ols_hat_mul_X hu, sub_self]
  have hres : ∀ y, olsResid X y = (1 - olsHat X) *ᵥ olsErr X β y := by
    intro y
    rw [olsResid, ols_fitted_eq, olsErr, mulVec_sub, mulVec_mulVec, hMX, zero_mulVec, sub_zero,
      sub_mulVec, one_mulVec]
  have hr : ∀ ω, olsRss X (Y ω) = ∑ i, ((1 - olsHat X) i ⬝ᵥ olsErr X β (Y ω)) *
      ((1 - olsHat X) i ⬝ᵥ olsErr X β (Y ω)) := by
    intro ω
    rw [olsRss, hres]
    rfl
  have hMM : (1 - olsHat X) * (1 - olsHat X)ᵀ = 1 - olsHat X := by
    rw [transpose_sub, transpose_one, ols_hat_transpose]
    simp only [sub_mul, mul_sub, one_mul, mul_one, ols_hat_mul_self hu, sub_self, sub_zero]
  have htr : ∑ i, (1 - olsHat X) i ⬝ᵥ (1 - olsHat X) i = (n : ℝ) - p := by
    calc ∑ i, (1 - olsHat X) i ⬝ᵥ (1 - olsHat X) i
        = trace ((1 - olsHat X) * (1 - olsHat X)ᵀ) := rfl
      _ = (n : ℝ) - p := by rw [hMM, ols_trace_resid hu]
  have hE : ∫ ω, olsRss X (Y ω) ∂P = ((n : ℝ) - p) * σ2 := by
    simp only [hr]
    have hc : ∀ i, ∫ ω, ((1 - olsHat X) i ⬝ᵥ olsErr X β (Y ω)) *
        ((1 - olsHat X) i ⬝ᵥ olsErr X β (Y ω)) ∂P = σ2 * ((1 - olsHat X) i ⬝ᵥ (1 - olsHat X) i) :=
      fun i => (ols_dot_err_cross h _ _).2
    rw [integral_finsetSum _ fun i _ =>
      (ols_dot_err_cross h ((1 - olsHat X) i) ((1 - olsHat X) i)).1]
    simp only [hc]
    rw [← mul_sum, htr, mul_comm]
  have hnp : (n : ℝ) - p ≠ 0 := by
    have := h.lt
    have : (p : ℝ) < n := by exact_mod_cast this
    linarith
  refine ⟨hE, ?_⟩
  simp only [olsS2]
  rw [integral_div, hE, mul_div_cancel_left₀ _ hnp]

end Moments

/-! ### Diagnostics -/

/-- The **hat value** of observation `i` is the diagonal entry `h_ii` of the hat matrix `H`. -/
@[book "def:ols-hat-value"]
def olsHatValue (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) : ℝ :=
  olsHat X i i

/-- Let `X` be an `n × p` matrix of rank `p` with an intercept column. Then `1/n ≤ h_ii ≤ 1` for
each `i`, and `∑ h_ii = p`. -/
@[book "prop:ols-hat-value-bounds"]
theorem ols_hat_value_bounds (hX : X.rank = p) (hI : OlsHasIntercept X) (i : Fin n) :
    1 / (n : ℝ) ≤ olsHatValue X i ∧ olsHatValue X i ≤ 1 ∧ ∑ k, olsHatValue X k = p := by
  have hu := ols_isUnit hX
  obtain ⟨j, hj⟩ := hI
  have hsym : ∀ a b, olsHat X b a = olsHat X a b := fun a b =>
    congrFun (congrFun (ols_hat_transpose (X := X)) a) b
  have hsq : ∑ k, olsHat X i k ^ 2 = olsHatValue X i := by
    have e := congrFun (congrFun (ols_hat_mul_self hu) i) i
    rw [Matrix.mul_apply] at e
    rw [olsHatValue, ← e]
    exact sum_congr rfl fun k _ => by rw [hsym k i, sq]
  have hones : ∑ k, olsHat X i k = 1 := by
    have e := congrFun (congrFun (ols_hat_mul_X hu) i) j
    rw [Matrix.mul_apply] at e
    simp only [hj, mul_one] at e
    exact e
  have hn : (0 : ℝ) < n := by
    have : 0 < n := Fin.pos i
    exact_mod_cast this
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) (fun k => olsHat X i k)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    hones, hsq] at cs
  have hlow : 1 / (n : ℝ) ≤ olsHatValue X i := by
    rw [div_le_iff₀ hn]
    linarith
  have hsingle : olsHat X i i ^ 2 ≤ ∑ k, olsHat X i k ^ 2 :=
    Finset.single_le_sum (f := fun k => olsHat X i k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ i)
  rw [hsq] at hsingle
  have hpos : 0 < olsHatValue X i := lt_of_lt_of_le (one_div_pos.2 hn) hlow
  refine ⟨hlow, ?_, ols_hat_trace hu⟩
  change olsHatValue X i ^ 2 ≤ olsHatValue X i at hsingle
  nlinarith

/-- The least squares estimate `β̂_(i)` from the data without observation `i`. The sample has
`n + 1` observations. -/
def olsBetaDel (X : Matrix (Fin (n + 1)) (Fin p) ℝ) (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    Fin p → ℝ :=
  olsBeta (X.submatrix i.succAbove id) (y ∘ i.succAbove)

/-- The **Cook's distance** of observation `i` is `D_i = ‖X β̂ - X β̂_(i)‖² / (p s²)`.

In Lean: the sample has `n + 1` observations. -/
@[book "def:ols-cooks-distance"]
def olsCook (X : Matrix (Fin (n + 1)) (Fin p) ℝ) (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  (X *ᵥ olsBeta X y - X *ᵥ olsBetaDel X y i) ⬝ᵥ (X *ᵥ olsBeta X y - X *ᵥ olsBetaDel X y i) /
    (p * olsS2 X y)

/-- The total sum of squares `TSS = ∑ (Y_i - Ȳ)²`. -/
def olsTss (y : Fin n → ℝ) : ℝ :=
  ∑ i, (y i - descMean y) ^ 2

/-- The explained sum of squares `ESS = ∑ (Ŷ_i - Ȳ)²`. -/
def olsEss (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, (olsFitted X y i - descMean y) ^ 2

/-- The coefficient of determination `R² = ESS / TSS`. -/
def olsR2 (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  olsEss X y / olsTss y

/-- If `X` has an intercept column, then `TSS = ESS + RSS`. So `R² = ESS/TSS = 1 - RSS/TSS`
lies in `[0, 1]`. For a line, `R² = r²`, the square of the correlation of `x` and `y`.

In Lean: the first two sentences, for `TSS > 0` in the second.

Partial: That `R² = r²` for a line is left out. -/
@[book "prop:ols-r2-decomposition"]
theorem ols_r2_decomposition (hX : X.rank = p) (hI : OlsHasIntercept X) (y : Fin n → ℝ) :
    olsTss y = olsEss X y + olsRss X y ∧
      (0 < olsTss y →
        olsR2 X y = 1 - olsRss X y / olsTss y ∧ 0 ≤ olsR2 X y ∧ olsR2 X y ≤ 1) := by
  have hu := ols_isUnit hX
  have hsum := ols_resid_sum hu y hI
  have horth : ∑ i, olsFitted X y i * olsResid X y i = 0 := ols_fitted_resid hu y
  have he : ∀ i, (y i - descMean y) ^ 2 = (olsFitted X y i - descMean y) ^ 2 +
      olsResid X y i * olsResid X y i + 2 * (olsFitted X y i * olsResid X y i) -
      2 * descMean y * olsResid X y i := by
    intro i
    simp only [olsResid, Pi.sub_apply]
    ring
  have h1 : olsTss y = olsEss X y + olsRss X y := by
    rw [olsTss, sum_congr rfl fun i _ => he i, sum_sub_distrib, sum_add_distrib,
      sum_add_distrib, ← mul_sum, ← mul_sum, horth, hsum]
    change _ = olsEss X y + ∑ i, olsResid X y i * olsResid X y i
    rw [olsEss]
    ring
  refine ⟨h1, fun ht => ?_⟩
  have hE : 0 ≤ olsEss X y := sum_nonneg fun i _ => sq_nonneg _
  have hR : 0 ≤ olsRss X y := by
    simp only [olsRss, dotProduct]
    exact sum_nonneg fun i _ => mul_self_nonneg (olsResid X y i)
  refine ⟨?_, div_nonneg hE ht.le, ?_⟩
  · rw [olsR2, eq_sub_iff_add_eq, ← add_div, ← h1, div_self ht.ne']
  · rw [olsR2, div_le_one ht]
    linarith

/-! ### Ridge regression and cross-validation -/

/-- Let `λ > 0`. The **ridge regression** estimator is `β̂_λ = (XᵀX + λ I_p)⁻¹XᵀY`. It is the
unique minimum of `‖Y - X b‖² + λ‖b‖²`.

In Lean: the formula.

Partial: That it is the unique minimum of `‖Y - Xb‖² + λ‖b‖²` is left out. -/
@[book "def:ols-ridge"]
def olsRidge (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *ᵥ (Xᵀ *ᵥ y)

/-- Let `ŷ_(i) = x_iᵀ β̂_(i)` be the prediction of `Y_i` from the fit without observation `i`.
The leave-one-out **cross-validation** error of the model is `CV = (1/n) ∑ (Y_i - ŷ_(i))²`.

In Lean: the sample has `n + 1` observations. -/
@[book "def:ols-loocv"]
def olsCV (X : Matrix (Fin (n + 1)) (Fin p) ℝ) (y : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i, (y i - X i ⬝ᵥ olsBetaDel X y i) ^ 2) / (n + 1)

section

open scoped NNReal

/-! ### Normal errors -/

section NormalErrors

open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Fin n → ℝ} {β : Fin p → ℝ}
  {σ2 : ℝ}

/-- A normal vector with the covariance matrix `σ² I` is `μ + σ Z` for a standard normal vector
`Z`. -/
theorem sdist_mvn_iso {m : ℕ} {W : Ω → Fin m → ℝ} {μ : Fin m → ℝ} (hσ : 0 < σ2)
    (h : SdistIsMvn P W μ (σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))) :
    ∃ Z : Ω → Fin m → ℝ, SdistStd P Z ∧ ∀ ω, W ω = μ + √σ2 • Z ω := by
  obtain ⟨k, A, Z, hZ, hS, hW⟩ := h
  have hs : √σ2 ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
  have hV : ((√σ2)⁻¹ • A) * ((√σ2)⁻¹ • A)ᵀ = 1 := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hS, smul_smul, ← mul_inv,
      Real.mul_self_sqrt hσ.le, inv_mul_cancel₀ hσ.ne', one_smul]
  refine ⟨_, (sdist_std_of_map hZ).orth hV, fun ω => ?_⟩
  rw [hW, smul_mulVec, smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- The matrix `(XᵀX)⁻¹ Xᵀ`, which takes the data to the least squares estimate. -/
def olsG (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin n) ℝ := (Xᵀ * X)⁻¹ * Xᵀ

theorem ols_g_transpose : (olsG X)ᵀ = X * (Xᵀ * X)⁻¹ := by
  rw [olsG, transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_mul,
    transpose_transpose]

theorem ols_g_mul_transpose (hu : IsUnit (Xᵀ * X).det) : olsG X * (olsG X)ᵀ = (Xᵀ * X)⁻¹ := by
  rw [ols_g_transpose, olsG, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ X, mul_nonsing_inv _ hu,
    Matrix.mul_one]

theorem ols_proj_transpose : (1 - olsHat X)ᵀ = 1 - olsHat X := by
  rw [transpose_sub, transpose_one, ols_hat_transpose]

theorem ols_proj_mul_self (hu : IsUnit (Xᵀ * X).det) :
    (1 - olsHat X) * (1 - olsHat X) = 1 - olsHat X := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, ols_hat_mul_self hu,
    sub_self, sub_zero]

theorem ols_proj_mul_g (hu : IsUnit (Xᵀ * X).det) : (1 - olsHat X) * (olsG X)ᵀ = 0 := by
  rw [ols_g_transpose, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, ols_hat_mul_X hu,
    sub_self, Matrix.zero_mul]

theorem ols_resid_err (hu : IsUnit (Xᵀ * X).det) (y : Fin n → ℝ) (β : Fin p → ℝ) :
    olsResid X y = (1 - olsHat X) *ᵥ olsErr X β y := by
  rw [olsResid, ols_fitted_eq, olsErr, sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec,
    ols_hat_mul_X hu]
  abel

/-- With the errors `σ z`, the residual sum of squares is `σ² zᵀ(I - H)z`. -/
theorem ols_rss_err (hu : IsUnit (Xᵀ * X).det) (hσ : 0 < σ2) {y z : Fin n → ℝ}
    (h : olsErr X β y = √σ2 • z) : olsRss X y = σ2 * (z ⬝ᵥ ((1 - olsHat X) *ᵥ z)) := by
  rw [olsRss, ols_resid_err hu y β, h, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt hσ.le,
    sdist_quad_eq ols_proj_transpose (ols_proj_mul_self hu)]

/-- With the errors `σ z`, the estimate `aᵀβ̂` is `aᵀβ + σ cᵀz` for `c = X (XᵀX)⁻¹ a`. -/
theorem ols_dot_err (hu : IsUnit (Xᵀ * X).det) {y z : Fin n → ℝ}
    (h : olsErr X β y = √σ2 • z) (a : Fin p → ℝ) :
    a ⬝ᵥ olsBeta X y - a ⬝ᵥ β = √σ2 * (((olsG X)ᵀ *ᵥ a) ⬝ᵥ z) := by
  rw [ols_beta_eq hu y β, dotProduct_add, add_sub_cancel_left, h, mulVec_smul, dotProduct_smul,
    smul_eq_mul, dotProduct_mulVec, mulVec_transpose]
  rfl

theorem ols_proj_trace (hu : IsUnit (Xᵀ * X).det) (hpn : p < n) :
    (1 - olsHat X).trace = (n - p : ℕ) := by
  rw [ols_trace_resid hu, Nat.cast_sub hpn.le]

theorem ols_proj_c (hu : IsUnit (Xᵀ * X).det) (a : Fin p → ℝ) :
    (1 - olsHat X) *ᵥ ((olsG X)ᵀ *ᵥ a) = 0 := by
  rw [mulVec_mulVec, ols_proj_mul_g hu, zero_mulVec]

theorem ols_c_dot (hu : IsUnit (Xᵀ * X).det) (a : Fin p → ℝ) :
    ((olsG X)ᵀ *ᵥ a) ⬝ᵥ ((olsG X)ᵀ *ᵥ a) = a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ a) := by
  rw [← ols_g_mul_transpose hu, ← mulVec_mulVec, dotProduct_mulVec a, ← mulVec_transpose]

/-- The number `q = aᵀ(XᵀX)⁻¹a` is positive for `a ≠ 0`. -/
theorem ols_q_pos (hu : IsUnit (Xᵀ * X).det) {a : Fin p → ℝ} (ha : a ≠ 0) :
    0 < a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ a) := by
  rw [← ols_c_dot hu]
  refine lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _) fun h0 => ha ?_
  have h1 := dotProduct_self_eq_zero.1 h0.symm
  have h2 : Xᵀ *ᵥ ((olsG X)ᵀ *ᵥ a) = a := by
    rw [ols_g_transpose, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, one_mulVec]
  rw [← h2, h1, mulVec_zero]

/-- The estimated standard error `s √q`, with the errors `σ z`. -/
theorem ols_s_err (hu : IsUnit (Xᵀ * X).det) (hpn : p < n) (hσ : 0 < σ2) {y z : Fin n → ℝ}
    (h : olsErr X β y = √σ2 • z) :
    √(olsS2 X y) = √σ2 * √(z ⬝ᵥ ((1 - olsHat X) *ᵥ z) / (n - p : ℕ)) := by
  rw [olsS2, ols_rss_err hu hσ h, Nat.cast_sub hpn.le, mul_div_assoc, Real.sqrt_mul hσ.le]

/-- The `t` law and the coverage for `aᵀβ̂`, with `a ≠ 0`. -/
theorem ols_t_aux (h : OlsLinearModel P X Y β σ2) (hN : OlsNormalErrors P X Y β σ2)
    {a : Fin p → ℝ} (ha : a ≠ 0) :
    P.map (fun ω => (a ⬝ᵥ olsBeta X (Y ω) - a ⬝ᵥ β) /
      (√(olsS2 X (Y ω)) * √(a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ a)))) = sdistT (n - p) ∧
    ∀ t α : ℝ, α < 1 → (sdistT (n - p)).real (Set.Ioi t) = α / 2 →
      P.real {ω | |a ⬝ᵥ olsBeta X (Y ω) - a ⬝ᵥ β| ≤
        t * √(olsS2 X (Y ω)) * √(a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ a))} = 1 - α := by
  have hu := ols_isUnit h.rank_eq
  have hs : 0 < √σ2 := Real.sqrt_pos.2 h.pos
  have hq := Real.sqrt_pos.2 (ols_q_pos hu ha)
  have hc : ((olsG X)ᵀ *ᵥ a) ⬝ᵥ ((olsG X)ᵀ *ᵥ a) = √(a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ a)) ^ 2 := by
    rw [Real.sq_sqrt (ols_q_pos hu ha).le, ols_c_dot hu]
  have hr : 0 < n - p := Nat.sub_pos_of_lt h.lt
  obtain ⟨Z, hZ, he⟩ := sdist_mvn_iso h.pos hN
  have he' : ∀ ω, olsErr X β (Y ω) = √σ2 • Z ω := fun ω => by rw [he, zero_add]
  constructor
  · refine Eq.trans ?_ (hZ.t_law ols_proj_transpose (ols_proj_mul_self hu)
      (ols_proj_trace hu h.lt) (ols_proj_c hu a) hq hc)
    congr 1
    funext ω
    rw [ols_dot_err hu (he' ω), ols_s_err hu h.lt h.pos (he' ω), mul_assoc,
      mul_div_mul_left _ _ hs.ne', div_div, mul_comm (√(a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ a)))]
  · intro t α hα ht
    rw [← hZ.t_cover ols_proj_transpose (ols_proj_mul_self hu) hr (ols_proj_trace hu h.lt)
      (ols_proj_c hu a) hq hc hα ht]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [ols_dot_err hu (he' ω), ols_s_err hu h.lt h.pos (he' ω), abs_mul, abs_of_pos hs]
    set S := √(Z ω ⬝ᵥ ((1 - olsHat X) *ᵥ Z ω) / (n - p : ℕ))
    have e : t * (√σ2 * S) * √(a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ a)) =
        √σ2 * (t * √(a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ a)) * S) := by ring
    rw [e, mul_le_mul_iff_right₀ hs]

/-- Assume the linear model with normal errors, and let `c_jj` be the entry `(j, j)` of
`(XᵀX)⁻¹`. Then

1. `β̂ ∼ N_p(β, σ² (XᵀX)⁻¹)`;
2. `(n - p) s² / σ² = RSS / σ² ∼ χ²(n - p)`;
3. `β̂` and `s²` are independent;
4. for each `j`, `T_j = (β̂_j - β_j) / (s √c_jj) ∼ t(n - p)`. -/
@[book "thm:ols-normal-inference"]
theorem ols_normal_inference (h : OlsLinearModel P X Y β σ2) (hN : OlsNormalErrors P X Y β σ2) :
    SdistIsMvn P (fun ω => olsBeta X (Y ω)) β (σ2 • (Xᵀ * X)⁻¹) ∧
    ((∀ y, ((n : ℝ) - p) * olsS2 X y / σ2 = olsRss X y / σ2) ∧
      P.map (fun ω => olsRss X (Y ω) / σ2) = sdistChiSq (n - p)) ∧
    IndepFun (fun ω => olsBeta X (Y ω)) (fun ω => olsS2 X (Y ω)) P ∧
    ∀ j, P.map (fun ω => (olsBeta X (Y ω) j - β j) / (√(olsS2 X (Y ω)) * √((Xᵀ * X)⁻¹ j j))) =
      sdistT (n - p) := by
  have hu := ols_isUnit h.rank_eq
  obtain ⟨Z, hZ, he⟩ := sdist_mvn_iso h.pos hN
  have he' : ∀ ω, olsErr X β (Y ω) = √σ2 • Z ω := fun ω => by rw [he, zero_add]
  have hnp : (n : ℝ) - p ≠ 0 := sub_ne_zero.2 (Nat.cast_lt.2 h.lt).ne'
  have hb : ∀ ω, olsBeta X (Y ω) = β + √σ2 • (olsG X *ᵥ Z ω) := fun ω => by
    rw [ols_beta_eq hu (Y ω) β, he', mulVec_smul]
    rfl
  refine ⟨⟨n, √σ2 • olsG X, Z, hZ.law, ?_,
      fun ω => (hb ω).trans (by rw [smul_mulVec])⟩,
    ⟨fun y => by rw [olsS2, mul_div_cancel₀ _ hnp], ?_⟩, ?_, fun j => ?_⟩
  · rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt h.pos.le, ols_g_mul_transpose hu]
  · rw [← hZ.quad_law ols_proj_transpose (ols_proj_mul_self hu) (ols_proj_trace hu h.lt)]
    congr 1
    funext ω
    rw [ols_rss_err hu h.pos (he' ω), mul_div_cancel_left₀ _ h.pos.ne']
  · have h0 : olsG X * (1 - olsHat X)ᵀ = 0 := by
      have h1 := congrArg transpose (ols_proj_mul_g hu)
      rwa [transpose_mul, transpose_transpose, transpose_zero] at h1
    have h1 := (hZ.indep h0).comp (φ := fun v => β + √σ2 • v)
      (ψ := fun v => σ2 * (v ⬝ᵥ v) / ((n : ℝ) - p)) (by fun_prop)
      (by unfold dotProduct; fun_prop)
    have e1 : (fun v => β + √σ2 • v) ∘ (fun ω => olsG X *ᵥ Z ω) = fun ω => olsBeta X (Y ω) :=
      funext fun ω => (hb ω).symm
    have e2 : (fun v : Fin n → ℝ => σ2 * (v ⬝ᵥ v) / ((n : ℝ) - p)) ∘
        (fun ω => (1 - olsHat X) *ᵥ Z ω) = fun ω => olsS2 X (Y ω) := funext fun ω => by
      rw [Function.comp_apply, olsS2, ols_rss_err hu h.pos (he' ω),
        sdist_quad_eq ols_proj_transpose (ols_proj_mul_self hu)]
    rwa [e1, e2] at h1
  · have h1 := (ols_t_aux h hN (a := Pi.single j 1) (by simp)).1
    simpa using h1

/-- In the model with normal errors, let `ŷ_0 = x_0ᵀβ̂` be the estimate of the mean response
`μ_0 = x_0ᵀβ`, and let `q_0 = x_0ᵀ(XᵀX)⁻¹x_0`. Then `ŷ_0 ∼ N(μ_0, σ² q_0)` and
`(ŷ_0 - μ_0) / (s √q_0) ∼ t(n - p)`. So `ŷ_0 ± t_{n-p, α/2} s √q_0` covers `μ_0` with the
probability `1 - α`.

In Lean: `x_0 ≠ 0`, so that `q_0 > 0`, and `t` is a number with `P(T > t) = α/2` for
`T ∼ t(n - p)`. -/
@[book "prop:ols-mean-response"]
theorem ols_mean_response (h : OlsLinearModel P X Y β σ2) (hN : OlsNormalErrors P X Y β σ2)
    {x₀ : Fin p → ℝ} (hx : x₀ ≠ 0) {q₀ : ℝ} (hq : q₀ = x₀ ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ x₀)) :
    P.map (fun ω => x₀ ⬝ᵥ olsBeta X (Y ω)) = gaussianReal (x₀ ⬝ᵥ β) (σ2 * q₀).toNNReal ∧
    P.map (fun ω => (x₀ ⬝ᵥ olsBeta X (Y ω) - x₀ ⬝ᵥ β) / (√(olsS2 X (Y ω)) * √q₀)) =
      sdistT (n - p) ∧
    ∀ t α : ℝ, α < 1 → (sdistT (n - p)).real (Set.Ioi t) = α / 2 →
      P.real {ω | x₀ ⬝ᵥ β ∈ Set.Icc (x₀ ⬝ᵥ olsBeta X (Y ω) - t * √(olsS2 X (Y ω)) * √q₀)
        (x₀ ⬝ᵥ olsBeta X (Y ω) + t * √(olsS2 X (Y ω)) * √q₀)} = 1 - α := by
  subst hq
  have hu := ols_isUnit h.rank_eq
  obtain ⟨h1, h2⟩ := ols_t_aux h hN hx
  refine ⟨?_, h1, fun t α hα ht => ?_⟩
  · obtain ⟨Z, hZ, he⟩ := sdist_mvn_iso h.pos hN
    have he' : ∀ ω, olsErr X β (Y ω) = √σ2 • Z ω := fun ω => by rw [he, zero_add]
    have e : (fun ω => x₀ ⬝ᵥ olsBeta X (Y ω)) = (fun y => x₀ ⬝ᵥ β + y) ∘
        fun ω => (√σ2 • ((olsG X)ᵀ *ᵥ x₀)) ⬝ᵥ Z ω := funext fun ω => by
      rw [Function.comp_apply, smul_dotProduct, smul_eq_mul, ← ols_dot_err hu (he' ω)]
      ring
    rw [e, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hZ.dot_gauss _).aemeasurable,
      hZ.dot_law, gaussianReal_map_const_add, zero_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt h.pos.le, ols_c_dot hu]
  · rw [← h2 t α hα ht]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    rw [abs_le]
    constructor
    · rintro ⟨h3, h4⟩
      constructor <;> linarith
    · rintro ⟨h3, h4⟩
      constructor <;> linarith

/-- Two independent standard normal vectors form one standard normal vector. -/
theorem SdistStd.sum {ι κ : Type*} [Fintype ι] [Fintype κ] {Z : Ω → ι → ℝ} {W : Ω → κ → ℝ}
    (hZ : SdistStd P Z) (hW : SdistStd P W) (h : IndepFun Z W P) :
    SdistStd P fun ω => Sum.elim (Z ω) (W ω) := by
  have := hZ.prob
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeas hW.aemeas).1 h
  have h2 := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : ι ⊕ κ => gaussianReal 0 1)
  have hp : AEMeasurable (fun ω => (Z ω, W ω)) P := hZ.aemeas.prodMk hW.aemeas
  have e : (fun ω => Sum.elim (Z ω) (W ω)) =
      (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ κ => ℝ).symm ∘ fun ω => (Z ω, W ω) := by
    funext ω i
    cases i <;> rfl
  refine ⟨e ▸ h2.measurable.comp_aemeasurable hp, ?_⟩
  rw [e, ← AEMeasurable.map_map_of_aemeasurable h2.measurable.aemeasurable hp, h1, hZ.law,
    hW.law]
  exact h2.map_eq

/-- Let `Y_0 = x_0ᵀβ + ε_0`, where `ε_0 ∼ N(0, σ²)` is independent of `ε`. Then
`(Y_0 - ŷ_0) / (s √(1 + q_0)) ∼ t(n - p)`, and `ŷ_0 ± t_{n-p, α/2} s √(1 + q_0)` covers `Y_0`
with the probability `1 - α`.

In Lean: `ŷ_0 = x_0ᵀβ̂` and `q_0 = x_0ᵀ(XᵀX)⁻¹x_0`, and `t` is a number with `P(T > t) = α/2`
for `T ∼ t(n - p)`. -/
@[book "prop:ols-prediction-interval"]
theorem ols_prediction_interval (h : OlsLinearModel P X Y β σ2)
    (hN : OlsNormalErrors P X Y β σ2) {x₀ : Fin p → ℝ} {q₀ : ℝ}
    (hq : q₀ = x₀ ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ x₀)) {Y₀ : Ω → ℝ} (hY : Measurable Y₀)
    (hl : P.map (fun ω => Y₀ ω - x₀ ⬝ᵥ β) = gaussianReal 0 σ2.toNNReal)
    (hi : IndepFun (fun ω => olsErr X β (Y ω)) (fun ω => Y₀ ω - x₀ ⬝ᵥ β) P) :
    P.map (fun ω => (Y₀ ω - x₀ ⬝ᵥ olsBeta X (Y ω)) / (√(olsS2 X (Y ω)) * √(1 + q₀))) =
      sdistT (n - p) ∧
    ∀ t α : ℝ, α < 1 → (sdistT (n - p)).real (Set.Ioi t) = α / 2 →
      P.real {ω | Y₀ ω ∈ Set.Icc (x₀ ⬝ᵥ olsBeta X (Y ω) - t * √(olsS2 X (Y ω)) * √(1 + q₀))
        (x₀ ⬝ᵥ olsBeta X (Y ω) + t * √(olsS2 X (Y ω)) * √(1 + q₀))} = 1 - α := by
  have hu := ols_isUnit h.rank_eq
  have hs : 0 < √σ2 := Real.sqrt_pos.2 h.pos
  have hr : 0 < n - p := Nat.sub_pos_of_lt h.lt
  obtain ⟨Z, hZ, he⟩ := sdist_mvn_iso h.pos hN
  have he' : ∀ ω, olsErr X β (Y ω) = √σ2 • Z ω := fun ω => by rw [he, zero_add]
  have hq0 : 0 ≤ q₀ := by
    rw [hq, ← ols_c_dot hu]
    exact sum_nonneg fun i _ => mul_self_nonneg _
  have hq1 : 0 < √(1 + q₀) := Real.sqrt_pos.2 (by linarith)
  -- the vector of all errors, divided by `σ`
  have := hZ.prob
  have hσ : NNReal.sqrt σ2.toNNReal ≠ 0 := by
    rw [Ne, NNReal.sqrt_eq_zero, Real.toNNReal_eq_zero, not_le]
    exact h.pos
  have hσs : ((NNReal.sqrt σ2.toNNReal : ℝ≥0) : ℝ) = √σ2 := by
    rw [Real.coe_sqrt, Real.coe_toNNReal _ h.pos.le]
  have hW : SdistStd P fun ω (_ : Fin 1) => (Y₀ ω - x₀ ⬝ᵥ β) / √σ2 := by
    have h1 := sdist_std_of_iIndep (P := P) (Y := fun (_ : Fin 1) ω => Y₀ ω - x₀ ⬝ᵥ β)
      (m := fun _ => 0) iIndepFun.of_subsingleton (fun _ => by fun_prop) hσ
      (fun _ => by rw [hl, NNReal.sq_sqrt])
    simpa only [sub_zero, hσs] using h1
  have hZW : IndepFun Z (fun ω (_ : Fin 1) => (Y₀ ω - x₀ ⬝ᵥ β) / √σ2) P := by
    have h1 := hi.comp (φ := fun v => (√σ2)⁻¹ • v) (ψ := fun y (_ : Fin 1) => y / √σ2)
      (by fun_prop) (by fun_prop)
    have e1 : (fun v => (√σ2)⁻¹ • v) ∘ (fun ω => olsErr X β (Y ω)) = Z := funext fun ω => by
      rw [Function.comp_apply, he', smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rwa [e1] at h1
  have hV := hZ.sum hW hZW
  set A : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := fromBlocks (1 - olsHat X) 0 0 0 with hA
  set c : Fin n ⊕ Fin 1 → ℝ := Sum.elim (-((olsG X)ᵀ *ᵥ x₀)) (fun _ => 1) with hc
  have hA1 : Aᵀ = A := by
    rw [hA, fromBlocks_transpose, ols_proj_transpose, transpose_zero, transpose_zero,
      transpose_zero]
  have hA2 : A * A = A := by
    rw [hA, fromBlocks_multiply, ols_proj_mul_self hu]
    simp
  have hA3 : A.trace = (n - p : ℕ) := by
    rw [hA, sdist_trace_blocks, ols_proj_trace hu h.lt, trace_zero, add_zero]
  have hA4 : A *ᵥ c = 0 := by
    rw [hA, hc, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_neg,
      ols_proj_c hu]
    funext i
    cases i <;> simp
  have hA5 : c ⬝ᵥ c = √(1 + q₀) ^ 2 := by
    rw [Real.sq_sqrt (by linarith), hc, sumElim_dotProduct_sumElim, neg_dotProduct_neg,
      ols_c_dot hu, ← hq, add_comm]
    simp [dotProduct]
  have hQ : ∀ ω, Sum.elim (Z ω) (fun _ : Fin 1 => (Y₀ ω - x₀ ⬝ᵥ β) / √σ2) ⬝ᵥ
      (A *ᵥ Sum.elim (Z ω) fun _ : Fin 1 => (Y₀ ω - x₀ ⬝ᵥ β) / √σ2) =
        Z ω ⬝ᵥ ((1 - olsHat X) *ᵥ Z ω) := fun ω => by
    rw [hA, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
    simp
  have hc1 : ∀ ω, Y₀ ω - x₀ ⬝ᵥ olsBeta X (Y ω) =
      √σ2 * (c ⬝ᵥ Sum.elim (Z ω) fun _ : Fin 1 => (Y₀ ω - x₀ ⬝ᵥ β) / √σ2) := fun ω => by
    have h1 := ols_dot_err hu (he' ω) x₀
    have h2 : (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (fun _ => (Y₀ ω - x₀ ⬝ᵥ β) / √σ2) =
        (Y₀ ω - x₀ ⬝ᵥ β) / √σ2 := by simp [dotProduct]
    rw [hc, sumElim_dotProduct_sumElim, neg_dotProduct, mul_add, h2, mul_neg, ← h1,
      mul_div_cancel₀ _ hs.ne']
    ring
  constructor
  · refine Eq.trans ?_ (hV.t_law hA1 hA2 hA3 hA4 hq1 hA5)
    congr 1
    funext ω
    rw [hc1, ols_s_err hu h.lt h.pos (he' ω), hQ, mul_assoc, mul_div_mul_left _ _ hs.ne',
      div_div, mul_comm (√(1 + q₀))]
  · intro t α hα ht
    rw [← hV.t_cover hA1 hA2 hr hA3 hA4 hq1 hA5 hα ht]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    rw [hQ]
    set S := √(Z ω ⬝ᵥ ((1 - olsHat X) *ᵥ Z ω) / (n - p : ℕ)) with hS
    have h2 := hc1 ω
    set D := c ⬝ᵥ Sum.elim (Z ω) fun _ : Fin 1 => (Y₀ ω - x₀ ⬝ᵥ β) / √σ2
    have e : t * √(olsS2 X (Y ω)) * √(1 + q₀) = √σ2 * (t * √(1 + q₀) * S) := by
      rw [ols_s_err hu h.lt h.pos (he' ω)]
      ring
    rw [e, abs_le]
    constructor
    · rintro ⟨h3, h4⟩
      constructor
      · exact le_of_mul_le_mul_left (by linarith) hs
      · exact le_of_mul_le_mul_left (by linarith) hs
    · rintro ⟨h3, h4⟩
      have h5 := mul_le_mul_of_nonneg_left h3 hs.le
      have h6 := mul_le_mul_of_nonneg_left h4 hs.le
      constructor <;> linarith

end NormalErrors

end

/-! ### Deleting one observation -/

theorem ols_mulVec_eq_zero (hX : X.rank = p) {c : Fin p → ℝ} (hc : X *ᵥ c = 0) : c = 0 := by
  have hu := ols_isUnit hX
  calc c = ((Xᵀ * X)⁻¹ * (Xᵀ * X)) *ᵥ c := by rw [nonsing_inv_mul _ hu, one_mulVec]
    _ = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ c)) := by simp only [mulVec_mulVec]
    _ = 0 := by rw [hc, mulVec_zero, mulVec_zero]

theorem ols_rank_of_mulVec (h : ∀ c, X *ᵥ c = 0 → c = 0) : X.rank = p := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
  exact (injective_iff_map_eq_zero X.mulVecLin).2 fun c hc => h c hc

theorem ols_outer_mulVec (u w : Fin p → ℝ) : vecMulVec u u *ᵥ w = (u ⬝ᵥ w) • u := by
  ext a
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
  exact sum_congr rfl fun b _ => by ring

section Delete

variable {Z : Matrix (Fin (n + 1)) (Fin p) ℝ} {i : Fin (n + 1)}

theorem ols_del_gram (Z : Matrix (Fin (n + 1)) (Fin p) ℝ) (i : Fin (n + 1)) :
    (Z.submatrix i.succAbove id)ᵀ * Z.submatrix i.succAbove id =
      Zᵀ * Z - vecMulVec (Z i) (Z i) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.sub_apply, transpose_apply, submatrix_apply, id_eq,
    vecMulVec_apply, Fin.sum_univ_succAbove _ i]
  ring

theorem ols_del_rhs (Z : Matrix (Fin (n + 1)) (Fin p) ℝ) (y : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    (Z.submatrix i.succAbove id)ᵀ *ᵥ (y ∘ i.succAbove) = Zᵀ *ᵥ y - y i • Z i := by
  ext a
  simp only [mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, transpose_apply,
    submatrix_apply, id_eq, Function.comp_apply, Fin.sum_univ_succAbove _ i]
  ring

theorem ols_del_rank (h : (Z.submatrix i.succAbove id).rank = p) : Z.rank = p := by
  refine ols_rank_of_mulVec fun c hc => ols_mulVec_eq_zero h ?_
  ext k
  exact congrFun hc (i.succAbove k)

theorem ols_hat_value_eq (Z : Matrix (Fin (n + 1)) (Fin p) ℝ) (i : Fin (n + 1)) :
    olsHatValue Z i = Z i ⬝ᵥ ((Zᵀ * Z)⁻¹ *ᵥ Z i) := by
  rw [olsHatValue, olsHat, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [dotProduct, mulVec, Matrix.mul_apply, transpose_apply]

/-- A hat value is below 1 when the matrix without the row still has full rank. -/
theorem ols_hat_value_lt_one (h : (Z.submatrix i.succAbove id).rank = p) :
    olsHatValue Z i < 1 := by
  have hu := ols_isUnit (ols_del_rank h)
  have hsq : ∑ k, olsHat Z i k ^ 2 = olsHatValue Z i := by
    have e := congrFun (congrFun (ols_hat_mul_self hu) i) i
    rw [Matrix.mul_apply] at e
    rw [olsHatValue, ← e]
    refine sum_congr rfl fun k _ => ?_
    rw [sq, show olsHat Z k i = olsHat Z i k from
      congrFun (congrFun (ols_hat_transpose (X := Z)) i) k]
  have hle : olsHatValue Z i ^ 2 ≤ olsHatValue Z i := by
    have := Finset.single_le_sum (f := fun k => olsHat Z i k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ i)
    rwa [hsq] at this
  have hne : olsHatValue Z i ≠ 1 := by
    intro h1
    have hB : ((Z.submatrix i.succAbove id)ᵀ * Z.submatrix i.succAbove id) *ᵥ
        ((Zᵀ * Z)⁻¹ *ᵥ Z i) = 0 := by
      rw [ols_del_gram, sub_mulVec, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec,
        ols_outer_mulVec, ← ols_hat_value_eq, h1, one_smul, sub_self]
    have h0 : (Zᵀ * Z)⁻¹ *ᵥ Z i = 0 := by
      have hu' := ols_isUnit h
      have := congrArg
        (fun v => ((Z.submatrix i.succAbove id)ᵀ * Z.submatrix i.succAbove id)⁻¹ *ᵥ v) hB
      simpa only [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ hu', one_mulVec,
        Matrix.one_mul, mulVec_zero] using this
    rw [ols_hat_value_eq, h0, dotProduct_zero] at h1
    exact zero_ne_one h1
  have hle1 : olsHatValue Z i ≤ 1 := by nlinarith
  exact lt_of_le_of_ne hle1 hne

/-- Assume that `X` without row `i` still has rank `p`. Then `h_ii < 1`,
`β̂ - β̂_(i) = (XᵀX)⁻¹ x_i e_i / (1 - h_ii)` and `Y_i - x_iᵀ β̂_(i) = e_i / (1 - h_ii)`.

In Lean: the sample has `n + 1` observations. -/
@[book "lem:ols-delete-one"]
theorem ols_delete_one (h : (Z.submatrix i.succAbove id).rank = p) (y : Fin (n + 1) → ℝ) :
    olsHatValue Z i < 1 ∧
      olsBeta Z y - olsBetaDel Z y i =
        (olsResid Z y i / (1 - olsHatValue Z i)) • ((Zᵀ * Z)⁻¹ *ᵥ Z i) ∧
      y i - Z i ⬝ᵥ olsBetaDel Z y i = olsResid Z y i / (1 - olsHatValue Z i) := by
  have hlt := ols_hat_value_lt_one h
  have hu := ols_isUnit (ols_del_rank h)
  have hu' := ols_isUnit h
  have hne : 1 - olsHatValue Z i ≠ 0 := by linarith
  set e := olsResid Z y i with he
  set c := e / (1 - olsHatValue Z i) with hc
  set g := (Zᵀ * Z)⁻¹ *ᵥ Z i with hg
  have hZg : (Zᵀ * Z) *ᵥ g = Z i := by
    rw [hg, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hZb : (Zᵀ * Z) *ᵥ olsBeta Z y = Zᵀ *ᵥ y := by
    rw [olsBeta, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hgi : Z i ⬝ᵥ g = olsHatValue Z i := (ols_hat_value_eq Z i).symm
  have hei : e = y i - Z i ⬝ᵥ olsBeta Z y := rfl
  have hch : c * (1 - olsHatValue Z i) = e := div_mul_cancel₀ e hne
  have key : ((Z.submatrix i.succAbove id)ᵀ * Z.submatrix i.succAbove id) *ᵥ
      (olsBeta Z y - c • g) = (Z.submatrix i.succAbove id)ᵀ *ᵥ (y ∘ i.succAbove) := by
    rw [ols_del_rhs, ols_del_gram, sub_mulVec, mulVec_sub, mulVec_smul, hZb, hZg,
      ols_outer_mulVec, dotProduct_sub, dotProduct_smul, hgi, smul_eq_mul]
    ext a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(Z i a)) * hch - (Z i a) * hei
  have hdel : olsBetaDel Z y i = olsBeta Z y - c • g := by
    rw [olsBetaDel, olsBeta, ← key, mulVec_mulVec, nonsing_inv_mul _ hu', one_mulVec]
  refine ⟨hlt, ?_, ?_⟩
  · rw [hdel, sub_sub_cancel]
  · rw [hdel, dotProduct_sub, dotProduct_smul, hgi, smul_eq_mul]
    linear_combination -hch - hei

/-- If each design matrix without one row still has rank `p`, then
`Y_i - ŷ_(i) = e_i / (1 - h_ii)` and `CV = (1/n) ∑ (e_i / (1 - h_ii))²`.

In Lean: the sample has `n + 1` observations. -/
@[book "thm:ols-loocv-shortcut"]
theorem ols_loocv_shortcut (h : ∀ i, (Z.submatrix (Fin.succAbove i) id).rank = p)
    (y : Fin (n + 1) → ℝ) :
    (∀ i, y i - Z i ⬝ᵥ olsBetaDel Z y i = olsResid Z y i / (1 - olsHatValue Z i)) ∧
      olsCV Z y = (∑ i, (olsResid Z y i / (1 - olsHatValue Z i)) ^ 2) / (n + 1) := by
  have h1 := fun i => (ols_delete_one (h i) y).2.2
  refine ⟨h1, ?_⟩
  rw [olsCV]
  simp only [h1]

end Delete

/-! ### Simple regression -/

/-- Let `X` have the rows `(1, x_i)`, with `S_xx = ∑ (x_i - x̄)² > 0`. Then `(XᵀX)⁻¹` has the
entries `1/n + x̄²/S_xx`, `-x̄/S_xx`, `-x̄/S_xx` and `1/S_xx`, and
`h_ii = 1/n + (x_i - x̄)²/S_xx`.

In Lean: the statement on the variances is `ols_simple_moments`. -/
@[book "prop:ols-simple-formulas"]
theorem ols_simple_formulas (x : Fin n → ℝ) (hS : 0 < ∑ i, (x i - descMean x) ^ 2) :
    ((olsSimpleDesign x)ᵀ * olsSimpleDesign x)⁻¹ =
        !![1 / (n : ℝ) + descMean x ^ 2 / ∑ i, (x i - descMean x) ^ 2,
          -(descMean x / ∑ i, (x i - descMean x) ^ 2);
          -(descMean x / ∑ i, (x i - descMean x) ^ 2),
          1 / ∑ i, (x i - descMean x) ^ 2] ∧
      ∀ i, olsHatValue (olsSimpleDesign x) i =
        1 / (n : ℝ) + (x i - descMean x) ^ 2 / ∑ i, (x i - descMean x) ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := by
    rintro h0
    have : n = 0 := by exact_mod_cast h0
    subst this
    simp at hS
  have hsum : ∑ i, x i = n * descMean x := (descMean_mul x).symm
  have hsq : ∑ i, x i ^ 2 = ∑ i, (x i - descMean x) ^ 2 + n * descMean x ^ 2 := by
    rw [desc_variance_identity]
    ring
  have hG : (olsSimpleDesign x)ᵀ * olsSimpleDesign x =
      !![(n : ℝ), ∑ i, x i; ∑ i, x i, ∑ i, x i ^ 2] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [olsSimpleDesign, Matrix.mul_apply, sq, Function.swap]
  have hinv : ((olsSimpleDesign x)ᵀ * olsSimpleDesign x)⁻¹ =
        !![1 / (n : ℝ) + descMean x ^ 2 / ∑ i, (x i - descMean x) ^ 2,
          -(descMean x / ∑ i, (x i - descMean x) ^ 2);
          -(descMean x / ∑ i, (x i - descMean x) ^ 2),
          1 / ∑ i, (x i - descMean x) ^ 2] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hG, hsum, hsq]
    generalize (∑ i, (x i - descMean x) ^ 2) = S at hS
    generalize descMean x = m
    have hS' := hS.ne'
    rw [Matrix.one_fin_two, Matrix.mul_fin_two]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring
  refine ⟨hinv, fun i => ?_⟩
  have hv : olsHatValue (olsSimpleDesign x) i = olsSimpleDesign x i ⬝ᵥ
      (((olsSimpleDesign x)ᵀ * olsSimpleDesign x)⁻¹ *ᵥ olsSimpleDesign x i) := by
    rw [olsHatValue, olsHat, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [dotProduct, mulVec, Matrix.mul_apply, transpose_apply]
  rw [hv, hinv]
  generalize (∑ i, (x i - descMean x) ^ 2) = S at hS
  simp only [olsSimpleDesign, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val_zero,
    cons_val_one]
  ring

/-- In particular `Var β̂_1 = σ²/S_xx`, `Var β̂_0 = σ²(1/n + x̄²/S_xx)` and
`Cov(β̂_0, β̂_1) = -σ² x̄/S_xx`.

In Lean: the coefficients are numbered from `0`, and the moments are taken about the means
`β_0` and `β_1` of `β̂_0` and `β̂_1`. -/
@[book "prop:ols-simple-formulas"]
theorem ols_simple_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : Fin n → ℝ} {Y : Ω → Fin n → ℝ} {β : Fin 2 → ℝ} {σ2 : ℝ}
    (h : OlsLinearModel P (olsSimpleDesign x) Y β σ2)
    (hS : 0 < ∑ i, (x i - descMean x) ^ 2) :
    (∀ j, ∫ ω, olsBeta (olsSimpleDesign x) (Y ω) j ∂P = β j) ∧
      ∫ ω, (olsBeta (olsSimpleDesign x) (Y ω) 1 - β 1) ^ 2 ∂P =
        σ2 / ∑ i, (x i - descMean x) ^ 2 ∧
      ∫ ω, (olsBeta (olsSimpleDesign x) (Y ω) 0 - β 0) ^ 2 ∂P =
        σ2 * (1 / (n : ℝ) + descMean x ^ 2 / ∑ i, (x i - descMean x) ^ 2) ∧
      ∫ ω, (olsBeta (olsSimpleDesign x) (Y ω) 0 - β 0) *
          (olsBeta (olsSimpleDesign x) (Y ω) 1 - β 1) ∂P =
        -(σ2 * descMean x / ∑ i, (x i - descMean x) ^ 2) := by
  have hinv := (ols_simple_formulas x hS).1
  refine ⟨fun j => (ols_moments h j j).1, ?_, ?_, ?_⟩
  · simp only [sq]
    rw [(ols_moments h 1 1).2, hinv]
    simp [sq, div_eq_mul_inv]
  · simp only [sq]
    rw [(ols_moments h 0 0).2, hinv]
    simp [sq]
  · rw [(ols_moments h 0 1).2, hinv]
    simp only [of_apply, cons_val_zero, cons_val_one]
    ring

/-! ### Variance inflation -/

/-- The diagonal entry `(j, j)` of `(XᵀX)⁻¹` is `1/RSS_j`, where `RSS_j` is the residual sum of
squares of the regression of column `j` on the other columns. -/
theorem ols_inv_diag {Z : Matrix (Fin n) (Fin (p + 1)) ℝ} (hZ : Z.rank = p + 1)
    (j : Fin (p + 1)) :
    (Z.submatrix id j.succAbove).rank = p ∧
      (Zᵀ * Z)⁻¹ j j * olsRss (Z.submatrix id j.succAbove) (fun i => Z i j) = 1 := by
  have hr : (Z.submatrix id j.succAbove).rank = p := by
    refine ols_rank_of_mulVec fun c hc => ?_
    have h0 : Z *ᵥ (j.insertNth 0 c : Fin (p + 1) → ℝ) = 0 := by
      ext i
      have := congrFun hc i
      simp only [mulVec, dotProduct, submatrix_apply, id_eq] at this
      simp only [mulVec, dotProduct, Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove, mul_zero, zero_add]
      exact this
    have h1 := ols_mulVec_eq_zero hZ h0
    ext k
    have := congrFun h1 (j.succAbove k)
    simpa only [Fin.insertNth_apply_succAbove, Pi.zero_apply] using this
  refine ⟨hr, ?_⟩
  have hu := ols_isUnit hZ
  have hu' := ols_isUnit hr
  set W := Z.submatrix id j.succAbove with hW
  set x : Fin n → ℝ := fun i => Z i j with hx
  set g := olsBeta W x with hg
  set w : Fin (p + 1) → ℝ := j.insertNth 1 (-g) with hw
  have hZw : Z *ᵥ w = olsResid W x := by
    ext i
    simp only [mulVec, dotProduct, Fin.sum_univ_succAbove _ j, hw, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, mul_one, olsResid, olsFitted, Pi.sub_apply, Pi.neg_apply,
      mul_neg, sum_neg_distrib, hW, hx, submatrix_apply, id_eq, hg]
    ring
  have hrr : x ⬝ᵥ olsResid W x = olsRss W x := by
    have h1 := ols_fitted_resid hu' x
    have h2 : x = olsFitted W x + olsResid W x := by
      rw [olsResid]
      abel
    rw [olsRss]
    conv_lhs => rw [h2]
    rw [add_dotProduct, ← h2, h1, zero_add]
  have hA : (Zᵀ * Z) *ᵥ w = olsRss W x • (Pi.single j 1 : Fin (p + 1) → ℝ) := by
    rw [← mulVec_mulVec, hZw]
    ext k
    rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨l, rfl⟩
    · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      exact hrr
    · have h1 := congrFun (ols_normal_eq hu' x) l
      simp only [Pi.smul_apply, Pi.single_eq_of_ne (Fin.succAbove_ne j l), smul_zero]
      exact h1
  have hB : w = olsRss W x • ((Zᵀ * Z)⁻¹ *ᵥ (Pi.single j 1 : Fin (p + 1) → ℝ)) := by
    rw [← mulVec_smul, ← hA, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have hC := congrFun hB j
  simp only [hw, Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul, mulVec_single_one,
    col_apply] at hC
  linarith

/-- In the model with an intercept column, for each regressor `j` other than the intercept,
`Var β̂_j = σ² / (S_jj (1 - R_j²))`. Here `S_jj = ∑ (x_ij - x̄_j)²`, and `R_j²` is the
coefficient of determination of the regression of the regressor `j` on the other columns.

In Lean: the design matrix `Z` has `p + 1` columns, and the intercept is a column `k ≠ j`. The
variance is the mean of `(β̂_j - β_j)²`, with `E β̂_j = β_j` from `thm:ols-moments`. -/
@[book "prop:ols-vif"]
theorem ols_vif {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Matrix (Fin n) (Fin (p + 1)) ℝ} {Y : Ω → Fin n → ℝ} {β : Fin (p + 1) → ℝ} {σ2 : ℝ}
    (h : OlsLinearModel P Z Y β σ2) {j k : Fin (p + 1)} (hk : ∀ i, Z i k = 1) (hjk : k ≠ j) :
    ∫ ω, (olsBeta Z (Y ω) j - β j) ^ 2 ∂P =
      σ2 / ((∑ i, (Z i j - descMean fun i => Z i j) ^ 2) *
        (1 - olsR2 (Z.submatrix id j.succAbove) fun i => Z i j)) := by
  obtain ⟨hr, h1⟩ := ols_inv_diag h.rank_eq j
  have hI : OlsHasIntercept (Z.submatrix id j.succAbove) := by
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hjk
    exact ⟨l, fun i => by simp only [submatrix_apply, id_eq, hl, hk]⟩
  obtain ⟨h2, h3⟩ := ols_r2_decomposition hr hI fun i => Z i j
  have hR0 : 0 ≤ olsRss (Z.submatrix id j.succAbove) fun i => Z i j := by
    simp only [olsRss, dotProduct]
    exact sum_nonneg fun i _ => mul_self_nonneg _
  have hR : 0 < olsRss (Z.submatrix id j.succAbove) fun i => Z i j := by
    refine lt_of_le_of_ne hR0 fun h0 => ?_
    rw [← h0, mul_zero] at h1
    exact zero_ne_one h1
  have hE : 0 ≤ olsEss (Z.submatrix id j.succAbove) fun i => Z i j :=
    sum_nonneg fun i _ => sq_nonneg _
  have hT : 0 < olsTss fun i => Z i j := by linarith
  have hS : (∑ i, (Z i j - descMean fun i => Z i j) ^ 2) *
      (1 - olsR2 (Z.submatrix id j.succAbove) fun i => Z i j) =
        olsRss (Z.submatrix id j.succAbove) fun i => Z i j := by
    rw [(h3 hT).1, sub_sub_cancel]
    exact mul_div_cancel₀ _ hT.ne'
  have hv : ∫ ω, (olsBeta Z (Y ω) j - β j) ^ 2 ∂P = σ2 * (Zᵀ * Z)⁻¹ j j := by
    simp only [sq]
    exact (ols_moments h j j).2
  rw [hv, hS, eq_div_iff hR.ne', mul_assoc, h1, mul_one]

/-! ### Ridge regression in singular coordinates -/

section Ridge

variable {U : Matrix (Fin n) (Fin p) ℝ} {V : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}

/-- The ridge estimator in the coordinates of `V`. -/
theorem ols_ridge_coord (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hd : ∀ j, 0 < d j)
    (hX : X = U * diagonal d * Vᵀ) {lam : ℝ} (hl : 0 ≤ lam) (y : Fin n → ℝ) :
    olsRidge X lam y = V *ᵥ fun j => d j / (d j ^ 2 + lam) * (Uᵀ *ᵥ y) j := by
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hV
  have hpos : ∀ j, d j ^ 2 + lam ≠ 0 := fun j => by
    have := hd j
    positivity
  have hXt : Xᵀ = V * diagonal d * Uᵀ := by
    rw [hX]
    simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  have hG : Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ) =
      V * diagonal (fun j => d j ^ 2 + lam) * Vᵀ := by
    have h1 : Xᵀ * X = V * diagonal (fun j => d j ^ 2) * Vᵀ := by
      rw [hXt, hX]
      calc V * diagonal d * Uᵀ * (U * diagonal d * Vᵀ)
          = V * diagonal d * (Uᵀ * U) * diagonal d * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = V * (diagonal d * diagonal d) * Vᵀ := by
            rw [hU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [diagonal_mul_diagonal]
            simp only [sq]
    have h2 : diagonal (fun j => d j ^ 2 + lam) =
        diagonal (fun j => d j ^ 2) + lam • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab]
    rw [h1, h2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hV']
  have hinv : (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
      V * diagonal (fun j => (d j ^ 2 + lam)⁻¹) * Vᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hG]
    calc V * diagonal (fun j => d j ^ 2 + lam) * Vᵀ *
          (V * diagonal (fun j => (d j ^ 2 + lam)⁻¹) * Vᵀ)
        = V * diagonal (fun j => d j ^ 2 + lam) * (Vᵀ * V) *
            diagonal (fun j => (d j ^ 2 + lam)⁻¹) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (diagonal (fun j => d j ^ 2 + lam) * diagonal fun j => (d j ^ 2 + lam)⁻¹) *
            Vᵀ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [diagonal_mul_diagonal]
          simp only [mul_inv_cancel₀ (hpos _), diagonal_one, Matrix.mul_one, hV']
  rw [olsRidge, hinv, hXt, mulVec_mulVec]
  have h3 : V * diagonal (fun j => (d j ^ 2 + lam)⁻¹) * Vᵀ * (V * diagonal d * Uᵀ) =
      V * (diagonal (fun j => d j / (d j ^ 2 + lam)) * Uᵀ) := by
    calc V * diagonal (fun j => (d j ^ 2 + lam)⁻¹) * Vᵀ * (V * diagonal d * Uᵀ)
        = V * diagonal (fun j => (d j ^ 2 + lam)⁻¹) * (Vᵀ * V) * diagonal d * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * (diagonal (fun j => (d j ^ 2 + lam)⁻¹) * diagonal d) * Uᵀ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [diagonal_mul_diagonal, Matrix.mul_assoc]
          simp only [div_eq_inv_mul]
  rw [h3, ← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  ext j
  rw [mulVec_diagonal]

theorem ols_ridge_zero (y : Fin n → ℝ) : olsRidge X 0 y = olsBeta X y := by
  rw [olsRidge, olsBeta, zero_smul, add_zero]

/-- Let `X = U D Vᵀ`, where `U` is an `n × p` matrix with orthonormal columns `u_j`, `V` is an
orthogonal matrix with the columns `v_j`, and `D` is diagonal with the entries `d_j > 0`. Then
`β̂ = ∑ (u_jᵀY / d_j) v_j` and `β̂_λ = ∑ d_j²/(d_j² + λ) (u_jᵀY / d_j) v_j`.

In Lean: for every such decomposition and every `λ ≥ 0`. -/
@[book "prop:ols-ridge-svd"]
theorem ols_ridge_svd (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hd : ∀ j, 0 < d j)
    (hX : X = U * diagonal d * Vᵀ) {lam : ℝ} (hl : 0 ≤ lam) (y : Fin n → ℝ) :
    olsBeta X y = ∑ j, ((Uᵀ j ⬝ᵥ y) / d j) • Vᵀ j ∧
      olsRidge X lam y = ∑ j, (d j ^ 2 / (d j ^ 2 + lam) * ((Uᵀ j ⬝ᵥ y) / d j)) • Vᵀ j := by
  have key : ∀ {l : ℝ}, 0 ≤ l →
      olsRidge X l y = ∑ j, (d j ^ 2 / (d j ^ 2 + l) * ((Uᵀ j ⬝ᵥ y) / d j)) • Vᵀ j := by
    intro l hl
    rw [ols_ridge_coord hU hV hd hX hl]
    ext a
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      transpose_apply]
    refine sum_congr rfl fun j _ => ?_
    have h0 := (hd j).ne'
    have h1 : d j ^ 2 + l ≠ 0 := by
      have := hd j
      positivity
    field_simp
  refine ⟨?_, key hl⟩
  rw [← ols_ridge_zero, key le_rfl]
  refine sum_congr rfl fun j _ => ?_
  rw [add_zero, div_self (pow_ne_zero 2 (hd j).ne'), one_mul]

/-- In the model, let `θ = Vᵀβ`. The total mean squared error of the ridge estimator is
`M(λ) = E ‖β̂_λ - β‖² = ∑ (σ² d_j² + λ² θ_j²)/(d_j² + λ)²` for `λ ≥ 0`. There is a `λ_0 > 0`
with `M(λ) < M(0) = E ‖β̂ - β‖²` for all `0 < λ < λ_0`.

In Lean: for every decomposition `X = U D Vᵀ` as in `prop:ols-ridge-svd`, with `p ≥ 1` in the
second part. -/
@[book "thm:ols-ridge-mse"]
theorem ols_ridge_mse {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → Fin n → ℝ} {β : Fin p → ℝ} {σ2 : ℝ}
    (h : OlsLinearModel P X Y β σ2) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hd : ∀ j, 0 < d j)
    (hX : X = U * diagonal d * Vᵀ) :
    (∀ lam : ℝ, 0 ≤ lam →
      ∫ ω, (olsRidge X lam (Y ω) - β) ⬝ᵥ (olsRidge X lam (Y ω) - β) ∂P =
        ∑ j, (σ2 * d j ^ 2 + lam ^ 2 * (Vᵀ *ᵥ β) j ^ 2) / (d j ^ 2 + lam) ^ 2) ∧
    (0 < p → ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam < lam₀ →
      ∫ ω, (olsRidge X lam (Y ω) - β) ⬝ᵥ (olsRidge X lam (Y ω) - β) ∂P <
        ∫ ω, (olsBeta X (Y ω) - β) ⬝ᵥ (olsBeta X (Y ω) - β) ∂P) := by
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hV
  have hM : ∀ lam : ℝ, 0 ≤ lam →
      ∫ ω, (olsRidge X lam (Y ω) - β) ⬝ᵥ (olsRidge X lam (Y ω) - β) ∂P =
        ∑ j, (σ2 * d j ^ 2 + lam ^ 2 * (Vᵀ *ᵥ β) j ^ 2) / (d j ^ 2 + lam) ^ 2 := by
    intro lam hl
    have hpos : ∀ j, d j ^ 2 + lam ≠ 0 := fun j => by
      have := hd j
      positivity
    set θ := Vᵀ *ᵥ β with hθ
    have hβ : β = V *ᵥ θ := by rw [hθ, mulVec_mulVec, hV', one_mulVec]
    have hUY : ∀ ω j, (Uᵀ *ᵥ Y ω) j = d j * θ j + Uᵀ j ⬝ᵥ olsErr X β (Y ω) := by
      intro ω j
      have h1 : Y ω = X *ᵥ β + olsErr X β (Y ω) := by
        rw [olsErr]
        abel
      have h2 : Uᵀ *ᵥ (X *ᵥ β) = fun j => d j * θ j := by
        rw [hX, hθ, mulVec_mulVec]
        have : Uᵀ * (U * diagonal d * Vᵀ) = diagonal d * Vᵀ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
        rw [this, ← mulVec_mulVec]
        ext k
        rw [mulVec_diagonal]
      conv_lhs => rw [h1]
      rw [mulVec_add, h2]
      rfl
    have hsq : ∀ ω, (olsRidge X lam (Y ω) - β) ⬝ᵥ (olsRidge X lam (Y ω) - β) =
        ∑ j, ((d j / (d j ^ 2 + lam)) ^ 2 *
            ((Uᵀ j ⬝ᵥ olsErr X β (Y ω)) * (Uᵀ j ⬝ᵥ olsErr X β (Y ω))) +
          -(2 * (d j / (d j ^ 2 + lam)) * (lam * θ j / (d j ^ 2 + lam))) *
            (Uᵀ j ⬝ᵥ olsErr X β (Y ω)) + (lam * θ j / (d j ^ 2 + lam)) ^ 2) := by
      intro ω
      have h1 : olsRidge X lam (Y ω) - β = V *ᵥ fun j => d j / (d j ^ 2 + lam) *
          (Uᵀ j ⬝ᵥ olsErr X β (Y ω)) - lam * θ j / (d j ^ 2 + lam) := by
        have h2 : ∀ v : Fin p → ℝ, V *ᵥ v - β = V *ᵥ (v - θ) := fun v => by
          rw [mulVec_sub, ← hβ]
        rw [ols_ridge_coord hU hV hd hX hl, h2]
        congr 1
        ext j
        rw [Pi.sub_apply, hUY]
        have := hpos j
        field_simp
        ring
      rw [h1, dotProduct_mulVec, vecMul_mulVec, hV, vecMul_one]
      simp only [dotProduct]
      exact sum_congr rfl fun j _ => by ring
    have hi1 : ∀ j, Integrable (fun ω => (d j / (d j ^ 2 + lam)) ^ 2 *
        ((Uᵀ j ⬝ᵥ olsErr X β (Y ω)) * (Uᵀ j ⬝ᵥ olsErr X β (Y ω)))) P :=
      fun j => (ols_dot_err_cross h _ _).1.const_mul _
    have hi2 : ∀ j, Integrable (fun ω =>
        -(2 * (d j / (d j ^ 2 + lam)) * (lam * θ j / (d j ^ 2 + lam))) *
          (Uᵀ j ⬝ᵥ olsErr X β (Y ω))) P := fun j => (ols_dot_err_integrable h _).const_mul _
    have hi3 : ∀ j, Integrable (fun ω => (d j / (d j ^ 2 + lam)) ^ 2 *
        ((Uᵀ j ⬝ᵥ olsErr X β (Y ω)) * (Uᵀ j ⬝ᵥ olsErr X β (Y ω))) +
        -(2 * (d j / (d j ^ 2 + lam)) * (lam * θ j / (d j ^ 2 + lam))) *
          (Uᵀ j ⬝ᵥ olsErr X β (Y ω))) P := fun j => (hi1 j).add (hi2 j)
    have hi4 : ∀ j, Integrable (fun ω => (d j / (d j ^ 2 + lam)) ^ 2 *
        ((Uᵀ j ⬝ᵥ olsErr X β (Y ω)) * (Uᵀ j ⬝ᵥ olsErr X β (Y ω))) +
        -(2 * (d j / (d j ^ 2 + lam)) * (lam * θ j / (d j ^ 2 + lam))) *
          (Uᵀ j ⬝ᵥ olsErr X β (Y ω)) + (lam * θ j / (d j ^ 2 + lam)) ^ 2) P :=
      fun j => (hi3 j).add (integrable_const _)
    simp only [hsq]
    rw [integral_finsetSum _ fun j _ => hi4 j]
    refine sum_congr rfl fun j _ => ?_
    have hUj : Uᵀ j ⬝ᵥ Uᵀ j = 1 := by
      have := congrFun (congrFun hU j) j
      rw [Matrix.mul_apply] at this
      simpa only [Matrix.one_apply_eq, dotProduct, transpose_apply] using this
    rw [integral_add (hi3 j) (integrable_const _), integral_add (hi1 j) (hi2 j),
      integral_const_mul, integral_const_mul, (ols_dot_err_cross h _ _).2, ols_dot_err_mean h,
      integral_const, probReal_univ, one_smul, hUj]
    have := hpos j
    field_simp
    ring
  refine ⟨hM, fun hp => ?_⟩
  set θ := Vᵀ *ᵥ β with hθ
  have hT : 0 ≤ ∑ j, θ j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  refine ⟨σ2 / (1 + ∑ j, θ j ^ 2), div_pos h.pos (by linarith), fun lam hl hlt => ?_⟩
  have hbeta : ∀ ω, olsBeta X (Y ω) = olsRidge X 0 (Y ω) := fun ω => (ols_ridge_zero _).symm
  simp only [hbeta]
  rw [hM lam hl.le, hM 0 le_rfl]
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  refine sum_lt_sum_of_nonempty univ_nonempty fun j _ => ?_
  rw [lt_div_iff₀ (by linarith)] at hlt
  have h1 : θ j ^ 2 ≤ ∑ j, θ j ^ 2 :=
    Finset.single_le_sum (f := fun j => θ j ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : lam * θ j ^ 2 < σ2 := by nlinarith
  have hdj := hd j
  have hs := h.pos
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h3 : 0 < d j ^ 2 * lam * (σ2 - lam * θ j ^ 2) + d j ^ 2 * lam * σ2 + σ2 * lam ^ 2 := by
    have : 0 < σ2 - lam * θ j ^ 2 := by linarith
    positivity
  have h4 : (σ2 * d j ^ 2 + 0 ^ 2 * θ j ^ 2) * (d j ^ 2 + lam) ^ 2 -
      (σ2 * d j ^ 2 + lam ^ 2 * θ j ^ 2) * (d j ^ 2 + 0) ^ 2 =
        d j ^ 2 * (d j ^ 2 * lam * (σ2 - lam * θ j ^ 2) + d j ^ 2 * lam * σ2 + σ2 * lam ^ 2) := by
    ring
  have h5 := mul_pos (pow_pos hdj 2) h3
  linarith

end Ridge

end

end Math3.P2
