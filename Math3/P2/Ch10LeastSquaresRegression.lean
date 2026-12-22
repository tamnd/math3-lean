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

Not stated here: the covariance of the residuals, the formulas of simple regression, inference
in the normal linear model, the intervals for the mean response and for a new response, the
formulas for deleting one observation, the equality `R² = r²` for a line, variance inflation,
the minimum property of the ridge estimator, ridge regression in singular coordinates, the mean
squared error of ridge regression, and the shortcut for leave-one-out cross-validation.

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

In Lean: the first sentence, entry by entry. The second sentence is not stated. -/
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

In Lean: the first two sentences, for `TSS > 0` in the second. The third sentence is not
stated. -/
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

In Lean: the formula. The second sentence is not stated. -/
@[book "def:ols-ridge"]
def olsRidge (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *ᵥ (Xᵀ *ᵥ y)

/-- Let `ŷ_(i) = x_iᵀ β̂_(i)` be the prediction of `Y_i` from the fit without observation `i`.
The leave-one-out **cross-validation** error of the model is `CV = (1/n) ∑ (Y_i - ŷ_(i))²`.

In Lean: the sample has `n + 1` observations. -/
@[book "def:ols-loocv"]
def olsCV (X : Matrix (Fin (n + 1)) (Fin p) ℝ) (y : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i, (y i - X i ⬝ᵥ olsBetaDel X y i) ^ 2) / (n + 1)

end

end Math3.P2
