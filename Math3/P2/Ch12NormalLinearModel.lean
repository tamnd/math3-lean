/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Poisson.Basic
import Math3.P2.Ch04MaximumLikelihood
import Math3.P2.Ch06HypothesisTests
import Math3.P2.Ch10LeastSquaresRegression
import Math3.P2.Ch11AnalysisOfVariance

/-!
# P2 Chapter 12: the normal linear model

This module states and proves results of Chapter 12 of the volume P2.

* The normal linear model.
* Linear unbiased estimators, best linear unbiased estimators and estimable functions.
* Which functions are estimable.
* The Gauss-Markov theorem.
* Generalized and weighted least squares.
* The noncentral chi-squared and `F` laws.
* The general linear hypothesis and the confidence ellipsoids.
* The theorems of Craig and Cochran, and the law of an idempotent quadratic form.
* The mean and the law of the noncentral chi-squared variable, as a mixture.
* The `F` test, and its forms as a likelihood ratio test, a `t` test and an analysis of variance.
* The coverage of the ellipsoids, the shadows of Scheffé, and the band of Working and Hotelling.
* The maximum likelihood estimators, Aitken's theorem and the sandwich estimator.

Not stated here: the large sample results.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P2

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Finset
open scoped NNReal

variable {n p : ℕ}

/-! ### The model -/

/-- Let `X` be a known `n × p` matrix of rank `p`, with `p < n`. The **normal linear model** says
that `Y = X β + ε` with `ε ∼ N_n(0, σ² I_n)`, with the unknown parameters `β ∈ ℝ^p` and
`σ² > 0`. Equivalently, `Y ∼ N_n(X β, σ² I_n)`.

In Lean: `NlmModel P X Y β σ2` says this for the parameters `β` and `σ2` under `P`, in the form
`Y ∼ N_n(X β, σ² I_n)`. -/
@[book "def:nlm-normal-linear-model"]
structure NlmModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Ω → Fin n → ℝ) (β : Fin p → ℝ) (σ2 : ℝ) : Prop where
  rank_eq : X.rank = p
  lt : p < n
  pos : 0 < σ2
  normal : SdistIsMvn P Y (X *ᵥ β) (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ))

/-! ### Linear unbiased estimators -/

/-- An estimator of `θ = aᵀβ` is linear if it has the form `cᵀY` for a fixed vector `c ∈ ℝ^n`.
It is a **linear unbiased estimator** if in addition `E cᵀY = aᵀβ` for every `β ∈ ℝ^p`.

In Lean: in a model with `E ε = 0` the mean is `E cᵀY = cᵀXβ` (`nlm_mean_linear`), so the
condition is `cᵀXβ = aᵀβ` for every `β`. -/
@[book "def:nlm-linear-unbiased"]
def NlmLinearUnbiased (X : Matrix (Fin n) (Fin p) ℝ) (a : Fin p → ℝ) (c : Fin n → ℝ) : Prop :=
  ∀ β, c ⬝ᵥ (X *ᵥ β) = a ⬝ᵥ β

/-- A linear unbiased estimator `c_*ᵀY` of `θ` is the **best linear unbiased estimator** if
`Var c_*ᵀY ≤ Var cᵀY` for every linear unbiased estimator `cᵀY` of `θ` and every value of `β`
and `σ²`.

In Lean: in a model with `Cov ε = σ² I_n` the variance is `Var cᵀY = σ² ‖c‖²`
(`nlm_var_linear`), so the condition is `‖c_*‖² ≤ ‖c‖²`. -/
@[book "def:nlm-blue"]
def NlmBlue (X : Matrix (Fin n) (Fin p) ℝ) (a : Fin p → ℝ) (c : Fin n → ℝ) : Prop :=
  NlmLinearUnbiased X a c ∧ ∀ c', NlmLinearUnbiased X a c' → c ⬝ᵥ c ≤ c' ⬝ᵥ c'

/-- A linear function `aᵀβ` is an **estimable function** if it has at least one linear unbiased
estimator. -/
@[book "def:nlm-estimable"]
def NlmEstimable (X : Matrix (Fin n) (Fin p) ℝ) (a : Fin p → ℝ) : Prop :=
  ∃ c, NlmLinearUnbiased X a c

variable {X : Matrix (Fin n) (Fin p) ℝ}

/-- `cᵀY` is unbiased for `aᵀβ` if and only if `Xᵀc = a`. -/
theorem nlm_unbiased_iff {a : Fin p → ℝ} {c : Fin n → ℝ} :
    NlmLinearUnbiased X a c ↔ Xᵀ *ᵥ c = a := by
  constructor
  · intro h
    funext j
    have hj := h (Pi.single j 1)
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_single, dotProduct_single, mul_one,
      mul_one] at hj
    exact hj
  · intro h β
    rw [dotProduct_mulVec, ← mulVec_transpose, h]

/-- Let `X` be an `n × p` matrix of any rank.

1. The function `aᵀβ` is estimable if and only if `a` lies in the row space of `X`.
2. If `aᵀβ` is estimable, then `aᵀb` takes the same value for every solution `b` of the normal
equations `XᵀX b = Xᵀy`.

In Lean: `a` lies in the row space of `X` when `a = Xᵀc` for some `c`. -/
@[book "prop:nlm-estimable"]
theorem nlm_estimable (X : Matrix (Fin n) (Fin p) ℝ) (a : Fin p → ℝ) :
    (NlmEstimable X a ↔ ∃ c, Xᵀ *ᵥ c = a) ∧
      (NlmEstimable X a → ∀ y b b', (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ y → (Xᵀ * X) *ᵥ b' = Xᵀ *ᵥ y →
        a ⬝ᵥ b = a ⬝ᵥ b') := by
  refine ⟨exists_congr fun c => nlm_unbiased_iff, ?_⟩
  rintro ⟨c, hc⟩ y b b' hb hb'
  have hd : (Xᵀ * X) *ᵥ (b - b') = 0 := by
    rw [mulVec_sub, hb, hb', sub_self]
  have h0 : X *ᵥ (b - b') = 0 := by
    have hz : (X *ᵥ (b - b')) ⬝ᵥ (X *ᵥ (b - b')) = 0 := by
      rw [dotProduct_mulVec (X *ᵥ (b - b')) X (b - b'), ← mulVec_transpose, mulVec_mulVec, hd,
        zero_dotProduct]
    exact dotProduct_self_eq_zero.1 hz
  have h1 := hc (b - b')
  rw [h0, dotProduct_zero, dotProduct_sub] at h1
  linarith

/-! ### The Gauss-Markov theorem -/

/-- The vector `c₀ = X (XᵀX)⁻¹ a`, with `c₀ᵀY = aᵀβ̂`. -/
def nlmC0 (X : Matrix (Fin n) (Fin p) ℝ) (a : Fin p → ℝ) : Fin n → ℝ :=
  X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ a)

theorem nlm_c0_unbiased (hu : IsUnit (Xᵀ * X).det) (a : Fin p → ℝ) : Xᵀ *ᵥ nlmC0 X a = a := by
  simp only [nlmC0, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, one_mulVec]

theorem nlm_c0_dot (a : Fin p → ℝ) (y : Fin n → ℝ) :
    a ⬝ᵥ olsBeta X y = nlmC0 X a ⬝ᵥ y := by
  have hG : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  have h1 : (X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ a)) ⬝ᵥ y = ((Xᵀ * X)⁻¹ *ᵥ a) ⬝ᵥ (Xᵀ *ᵥ y) := by
    rw [dotProduct_comm (X *ᵥ _) y, dotProduct_mulVec y X, ← mulVec_transpose X y,
      dotProduct_comm]
  have h2 : a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) = ((Xᵀ * X)⁻¹ *ᵥ a) ⬝ᵥ (Xᵀ *ᵥ y) := by
    rw [dotProduct_mulVec a, ← mulVec_transpose, hG]
  rw [olsBeta, nlmC0, h1, h2]

theorem nlm_c0_split (hu : IsUnit (Xᵀ * X).det) {a : Fin p → ℝ} {c : Fin n → ℝ}
    (hc : NlmLinearUnbiased X a c) :
    c ⬝ᵥ c = nlmC0 X a ⬝ᵥ nlmC0 X a + (c - nlmC0 X a) ⬝ᵥ (c - nlmC0 X a) := by
  have hd : Xᵀ *ᵥ (c - nlmC0 X a) = 0 := by
    rw [mulVec_sub, nlm_unbiased_iff.1 hc, nlm_c0_unbiased hu, sub_self]
  have ho : ∀ w d, Xᵀ *ᵥ d = 0 → (X *ᵥ w) ⬝ᵥ d = 0 := by
    intro w d h0
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, h0, zero_dotProduct]
  have ho' : nlmC0 X a ⬝ᵥ (c - nlmC0 X a) = 0 := ho _ _ hd
  generalize nlmC0 X a = c0 at ho' ⊢
  simp only [sub_dotProduct, dotProduct_sub] at ho' ⊢
  rw [dotProduct_comm c c0]
  linarith

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Fin n → ℝ} {β : Fin p → ℝ}
  {σ2 : ℝ}

/-- In a model with `E ε = 0`, `E cᵀY = cᵀXβ`. -/
theorem nlm_mean_linear [IsProbabilityMeasure P] (h : OlsLinearModel P X Y β σ2)
    (c : Fin n → ℝ) : ∫ ω, c ⬝ᵥ Y ω ∂P = c ⬝ᵥ (X *ᵥ β) := by
  have e : ∀ ω, c ⬝ᵥ Y ω = c ⬝ᵥ (X *ᵥ β) + c ⬝ᵥ olsErr X β (Y ω) := by
    intro ω
    rw [olsErr, dotProduct_sub]
    ring
  simp only [e]
  rw [integral_add (integrable_const _) (ols_dot_err_integrable h c), ols_dot_err_mean h c,
    add_zero]
  simp

/-- In a model with `Cov ε = σ² I_n`, an unbiased `cᵀY` of `aᵀβ` has the variance
`E (cᵀY - aᵀβ)² = σ² ‖c‖²`. -/
theorem nlm_var_linear (h : OlsLinearModel P X Y β σ2) {a : Fin p → ℝ} {c : Fin n → ℝ}
    (hc : NlmLinearUnbiased X a c) :
    ∫ ω, (c ⬝ᵥ Y ω - a ⬝ᵥ β) ^ 2 ∂P = σ2 * (c ⬝ᵥ c) := by
  have e : ∀ ω, (c ⬝ᵥ Y ω - a ⬝ᵥ β) ^ 2 =
      (c ⬝ᵥ olsErr X β (Y ω)) * (c ⬝ᵥ olsErr X β (Y ω)) := by
    intro ω
    rw [olsErr, dotProduct_sub, ← hc β, sq]
  simp only [e]
  exact (ols_dot_err_cross h c c).2

/-- Assume `Y = X β + ε`, with `rank X = p`, `E ε = 0` and `Cov ε = σ² I_n`.

1. For every `a ∈ ℝ^p`, the estimator `aᵀβ̂` is the best linear unbiased estimator of `aᵀβ`.
Every other linear unbiased estimator of `aᵀβ` has a strictly larger variance.
2. If `C` is a `p × n` matrix with `CX = I_p`, then `β̃ = CY` is unbiased for `β`, and
`Cov β̃ - Cov β̂` is positive semidefinite.

In Lean: in part 1, `aᵀβ̂ = c₀ᵀY` with `c₀ = X (XᵀX)⁻¹ a`, and the variance of an unbiased
`cᵀY` is `E (cᵀY - aᵀβ)²`. In part 2, `Cov β̃ = σ² C Cᵀ`, `Cov β̂ = σ² (XᵀX)⁻¹`
(`ols_moments`), and the difference is positive semidefinite in the sense that
`vᵀ(σ² C Cᵀ - σ² (XᵀX)⁻¹) v ≥ 0` for every `v`. -/
@[book "thm:nlm-gauss-markov"]
theorem nlm_gauss_markov [IsProbabilityMeasure P] (h : OlsLinearModel P X Y β σ2) :
    (∀ a : Fin p → ℝ, (∀ y, a ⬝ᵥ olsBeta X y = nlmC0 X a ⬝ᵥ y) ∧ NlmBlue X a (nlmC0 X a) ∧
      ∀ c, NlmLinearUnbiased X a c → c ≠ nlmC0 X a →
        ∫ ω, (nlmC0 X a ⬝ᵥ Y ω - a ⬝ᵥ β) ^ 2 ∂P < ∫ ω, (c ⬝ᵥ Y ω - a ⬝ᵥ β) ^ 2 ∂P) ∧
    ∀ C : Matrix (Fin p) (Fin n) ℝ, C * X = 1 →
      (∀ j, ∫ ω, (C *ᵥ Y ω) j ∂P = β j) ∧
      (∀ j k, ∫ ω, ((C *ᵥ Y ω) j - β j) * ((C *ᵥ Y ω) k - β k) ∂P = σ2 * (C * Cᵀ) j k) ∧
      ∀ v, 0 ≤ v ⬝ᵥ ((σ2 • (C * Cᵀ) - σ2 • (Xᵀ * X)⁻¹) *ᵥ v) := by
  have hu := ols_isUnit h.rank_eq
  have hsq : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ v := fun v =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hub : ∀ a, NlmLinearUnbiased X a (nlmC0 X a) := fun a =>
    nlm_unbiased_iff.2 (nlm_c0_unbiased hu a)
  refine ⟨fun a => ⟨nlm_c0_dot a, And.intro (hub a) fun c hc => ?_, fun c hc hne => ?_⟩, ?_⟩
  · rw [nlm_c0_split hu hc]
    linarith [hsq (c - nlmC0 X a)]
  · have hpos : 0 < (c - nlmC0 X a) ⬝ᵥ (c - nlmC0 X a) := by
      refine lt_of_le_of_ne (hsq _) fun h0 => hne ?_
      exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h0.symm)
    rw [nlm_var_linear h (hub a), nlm_var_linear h hc, nlm_c0_split hu hc]
    exact mul_lt_mul_of_pos_left (by linarith) h.pos
  intro C hC
  have hb : ∀ ω j, (C *ᵥ Y ω) j = β j + C j ⬝ᵥ olsErr X β (Y ω) := by
    intro ω j
    have e : C *ᵥ Y ω = β + C *ᵥ olsErr X β (Y ω) := by
      rw [olsErr, mulVec_sub, mulVec_mulVec, hC, one_mulVec]
      abel
    rw [e, Pi.add_apply]
    rfl
  refine ⟨fun j => ?_, fun j k => ?_, fun v => ?_⟩
  · simp only [hb]
    rw [integral_add (integrable_const _) (ols_dot_err_integrable h _), ols_dot_err_mean h,
      add_zero]
    simp
  · simp only [hb, add_sub_cancel_left]
    rw [(ols_dot_err_cross h _ _).2]
    rfl
  · have hcv : Xᵀ *ᵥ (Cᵀ *ᵥ v) = v := by
      rw [mulVec_mulVec, ← transpose_mul, hC, transpose_one, one_mulVec]
    have hle := nlm_c0_split hu (nlm_unbiased_iff.2 hcv)
    have h1 : v ⬝ᵥ ((C * Cᵀ) *ᵥ v) = (Cᵀ *ᵥ v) ⬝ᵥ (Cᵀ *ᵥ v) := by
      rw [← mulVec_mulVec, dotProduct_mulVec v C, ← mulVec_transpose]
    have h2 : nlmC0 X v ⬝ᵥ nlmC0 X v = v ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ v) := by
      have e : nlmC0 X v ⬝ᵥ (X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ v)) =
          (Xᵀ *ᵥ nlmC0 X v) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ v) := by
        rw [dotProduct_mulVec (nlmC0 X v) X ((Xᵀ * X)⁻¹ *ᵥ v), mulVec_transpose X (nlmC0 X v)]
      rw [nlm_c0_unbiased hu v] at e
      exact e
    rw [sub_mulVec, dotProduct_sub]
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [h1, ← h2, hle]
    nlinarith [mul_nonneg h.pos.le (hsq (Cᵀ *ᵥ v - nlmC0 X v))]

end Moments

/-! ### Generalized least squares -/

/-- The generalized sum of squares `(y - X b)ᵀ V⁻¹ (y - X b)`. -/
@[book "def:nlm-gls"]
def nlmGlsS (X : Matrix (Fin n) (Fin p) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    (b : Fin p → ℝ) : ℝ :=
  (y - X *ᵥ b) ⬝ᵥ (V⁻¹ *ᵥ (y - X *ᵥ b))

/-- In the model with `Cov ε = σ² V`, the **generalized least squares** estimator is the vector
`β̂_GLS` that minimizes `(y - X b)ᵀ V⁻¹ (y - X b)`, namely `β̂_GLS = (XᵀV⁻¹X)⁻¹XᵀV⁻¹Y`.

In Lean: the formula.

Partial: That this vector minimizes `(y - Xb)ᵀ V⁻¹ (y - Xb)`, and the weighted sum of squares for a
diagonal `V`, is left out. -/
@[book "def:nlm-gls"]
def nlmGls (X : Matrix (Fin n) (Fin p) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    Fin p → ℝ :=
  (Xᵀ * V⁻¹ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (V⁻¹ *ᵥ y))

/-- When `V = diag(v_1, ..., v_n)`, the estimator minimizes `∑ w_i (y_i - x_iᵀ b)²` with the
weights `w_i = 1 / v_i`, and it is called **weighted least squares**.

In Lean: the weighted sum of squares. -/
@[book "def:nlm-gls"]
def nlmWlsS (X : Matrix (Fin n) (Fin p) ℝ) (w y : Fin n → ℝ) (b : Fin p → ℝ) : ℝ :=
  ∑ i, w i * (y i - (X *ᵥ b) i) ^ 2

/-! ### Noncentral laws -/

/-- The law of `‖Y‖²` for `Y ∼ N_r(μ, I_r)`. -/
@[book "def:nlm-noncentral-chi-squared"]
def nlmNcChiSqOf {r : ℕ} (μ : Fin r → ℝ) : Measure ℝ :=
  (Measure.pi fun i => gaussianReal (μ i) 1).map fun y => ∑ i, y i ^ 2

/-- Let `Y ∼ N_r(μ, I_r)` and `λ = ‖μ‖²`. The law of `‖Y‖²` is the **noncentral chi-squared
distribution** with `r` degrees of freedom and the noncentrality `λ`, written `χ²(r, λ)`.

In Lean: the law of `‖Y‖²` for the mean `μ = (√λ, 0, ..., 0)`. That the law depends on `μ`
only through `‖μ‖²` is `nlm_nc_param`. -/
@[book "def:nlm-noncentral-chi-squared"]
def nlmNcChiSq (r : ℕ) (lam : ℝ≥0) : Measure ℝ :=
  nlmNcChiSqOf fun i : Fin r => if i.val = 0 then √(lam : ℝ) else 0

/-- If `U ∼ χ²(q, λ)` and `W ∼ χ²(m)` are independent, the law of `(U/q)/(W/m)` is the
**noncentral F distribution** `F(q, m, λ)`. -/
@[book "def:nlm-noncentral-chi-squared"]
def nlmNcF (q m : ℕ) (lam : ℝ≥0) : Measure ℝ :=
  ((nlmNcChiSq q lam).prod (sdistChiSq m)).map fun x => x.1 / q / (x.2 / m)

/-! ### Linear hypotheses and confidence ellipsoids -/

/-- In the normal linear model, let `C` be a known `q × p` matrix of rank `q`, with
`1 ≤ q ≤ p`. The hypothesis `H₀ : Cβ = 0` is a **general linear hypothesis** with `q`
constraints.

In Lean: the conditions on `C`. -/
@[book "def:nlm-linear-hypothesis"]
def NlmLinearHyp {q : ℕ} (C : Matrix (Fin q) (Fin p) ℝ) : Prop :=
  C.rank = q ∧ 1 ≤ q ∧ q ≤ p

/-- The hypothesis `H₀ : Cβ = 0`. -/
@[book "def:nlm-linear-hypothesis"]
def NlmH0 {q : ℕ} (C : Matrix (Fin q) (Fin p) ℝ) (β : Fin p → ℝ) : Prop :=
  C *ᵥ β = 0

/-- In the normal linear model, the **confidence ellipsoid** for `β` at the level `1 - α` is the
set `E_α = {b ∈ ℝ^p : (β̂ - b)ᵀXᵀX(β̂ - b) ≤ p s² F_{p, n-p, α}}`.

In Lean: the upper point `F_{p, n-p, α}` is the argument `f`. -/
@[book "def:nlm-confidence-ellipsoid"]
def nlmEllipsoid (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (f : ℝ) : Set (Fin p → ℝ) :=
  {b | (olsBeta X y - b) ⬝ᵥ ((Xᵀ * X) *ᵥ (olsBeta X y - b)) ≤ p * olsS2 X y * f}

/-- For `q` independent combinations `Cβ`, the ellipsoid is
`{d ∈ ℝ^q : (Cβ̂ - d)ᵀM⁻¹(Cβ̂ - d) ≤ q s² F_{q, n-p, α}}`, with `M = C G Cᵀ`.

In Lean: `G = (XᵀX)⁻¹`, and the upper point `F_{q, n-p, α}` is the argument `f`. -/
@[book "def:nlm-confidence-ellipsoid"]
def nlmEllipsoidC {q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin q) (Fin p) ℝ)
    (y : Fin n → ℝ) (f : ℝ) : Set (Fin q → ℝ) :=
  {d | (C *ᵥ olsBeta X y - d) ⬝ᵥ ((C * (Xᵀ * X)⁻¹ * Cᵀ)⁻¹ *ᵥ (C *ᵥ olsBeta X y - d)) ≤
    q * olsS2 X y * f}

/-! ### Quadratic forms -/

section Quadratic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]

/-- A symmetric matrix `A` has a matrix `C` with `A C A = A`. -/
theorem nlm_pinv {A : Matrix ι ι ℝ} (hs : Aᵀ = A) : ∃ C : Matrix ι ι ℝ, A * C * A = A := by
  classical
  obtain ⟨U, d, h1, h2, -, -⟩ := sdist_spectral hs
  have h3 : diagonal d * diagonal (fun i => (d i)⁻¹) * diagonal d = diagonal d := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : d i = 0
    · simp [h]
    · rw [mul_inv_cancel₀ h, one_mul]
  refine ⟨U * diagonal (fun i => (d i)⁻¹) * Uᵀ, ?_⟩
  calc A * (U * diagonal (fun i => (d i)⁻¹) * Uᵀ) * A
      = (U * diagonal d * Uᵀ) * (U * diagonal (fun i => (d i)⁻¹) * Uᵀ) *
          (U * diagonal d * Uᵀ) := by rw [← h2]
    _ = U * (diagonal d * (Uᵀ * U) * diagonal (fun i => (d i)⁻¹) * (Uᵀ * U) * diagonal d) *
          Uᵀ := by simp only [Matrix.mul_assoc]
    _ = A := by rw [h1, Matrix.mul_one, Matrix.mul_one, h3, ← h2]

theorem nlm_quad_pinv {A C : Matrix ι ι ℝ} (hs : Aᵀ = A) (hC : A * C * A = A) (z : ι → ℝ) :
    z ⬝ᵥ (A *ᵥ z) = (A *ᵥ z) ⬝ᵥ (C *ᵥ (A *ᵥ z)) := by
  conv_lhs =>
    rw [← hC, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hs]

/-- Let `Z` be a standard normal vector in `ℝ^n`, and let `A` and `B` be symmetric `n × n`
matrices with `AB = 0`. Then `ZᵀAZ` and `ZᵀBZ` are independent. If `b ∈ ℝ^n` satisfies `Ab = 0`,
then `bᵀZ` and `ZᵀAZ` are independent. -/
@[book "prop:nlm-craig"]
theorem nlm_craig {Z : Ω → Fin n → ℝ} (hZ : P.map Z = sdistStdNormal n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) :
    (∀ B : Matrix (Fin n) (Fin n) ℝ, Bᵀ = B → A * B = 0 →
      IndepFun (fun ω => Z ω ⬝ᵥ (A *ᵥ Z ω)) (fun ω => Z ω ⬝ᵥ (B *ᵥ Z ω)) P) ∧
    ∀ b : Fin n → ℝ, A *ᵥ b = 0 →
      IndepFun (fun ω => b ⬝ᵥ Z ω) (fun ω => Z ω ⬝ᵥ (A *ᵥ Z ω)) P := by
  have h := sdist_std_of_map hZ
  obtain ⟨C, hC⟩ := nlm_pinv hA
  have hm : ∀ C : Matrix (Fin n) (Fin n) ℝ,
      Measurable fun w : Fin n → ℝ => w ⬝ᵥ (C *ᵥ w) := fun C => by
    simp only [dotProduct, mulVec]
    fun_prop
  constructor
  · intro B hB hAB
    obtain ⟨D, hD⟩ := nlm_pinv hB
    simp only [nlm_quad_pinv hA hC, nlm_quad_pinv hB hD]
    exact (h.indep (by rw [hB, hAB])).comp (hm C) (hm D)
  · intro b hb
    have h1 : (Matrix.of fun _ : Fin 1 => b) * Aᵀ = 0 := by
      ext i j
      have h2 := congrFun hb j
      rw [mulVec, dotProduct_comm] at h2
      exact h2
    have hm1 : Measurable fun v : Fin 1 → ℝ => v 0 := measurable_pi_apply 0
    have h3 := (h.indep h1).comp (φ := fun v : Fin 1 → ℝ => v 0)
      (ψ := fun w : Fin n → ℝ => w ⬝ᵥ (C *ᵥ w)) hm1 (hm C)
    simp only [nlm_quad_pinv hA hC]
    exact h3

/-- If `∏ (1 - 2 t d_i) = (1 - 2 t)^r` for small `t > 0`, then `r` of the numbers `d_i` are 1
and the others are 0. -/
theorem nlm_prod_eq {d : ι → ℝ} {r : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t, 0 < t → t < δ → ∏ i, (1 - 2 * (t * d i)) = (1 - 2 * t) ^ r) :
    (∀ i, d i = 0 ∨ d i = 1) ∧ #(univ.filter fun i => d i ≠ 0) = r := by
  have hp : (∏ i, (1 - Polynomial.C (2 * d i) * Polynomial.X)) =
      (1 - Polynomial.C 2 * Polynomial.X) ^ r := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite hδ).mono fun t ht => ?_)
    simp only [Set.mem_ofPred_eq, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    rw [← h t ht.1 ht.2]
    exact prod_congr rfl fun i _ => by ring
  have hev : ∀ x : ℝ, ∏ i, (1 - 2 * d i * x) = (1 - 2 * x) ^ r := fun x => by
    have h1 := congrArg (Polynomial.eval x) hp
    simpa only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] using h1
  have h1 : ∀ i, d i = 0 ∨ d i = 1 := fun i => by
    by_cases h0 : d i = 0
    · exact Or.inl h0
    · right
      have h2 := hev (1 / (2 * d i))
      have h3 : 1 - 2 * d i * (1 / (2 * d i)) = 0 := by
        rw [mul_one_div_cancel (mul_ne_zero two_ne_zero h0), sub_self]
      rw [prod_eq_zero (mem_univ i) h3] at h2
      have h4 := eq_zero_of_pow_eq_zero h2.symm
      have h5 : 2 * (1 / (2 * d i)) * d i = 1 := by field_simp
      have h6 : 2 * (1 / (2 * d i)) = 1 := by linarith
      rwa [h6, one_mul] at h5
  refine ⟨h1, ?_⟩
  have h2 := hev (-(1 / 2))
  have h3 : ∀ i, 1 - 2 * d i * (-(1 / 2)) = if d i ≠ 0 then (2 : ℝ) else 1 := fun i => by
    rcases h1 i with h | h <;> rw [h] <;> norm_num
  simp only [h3] at h2
  rw [prod_ite, prod_const, prod_const_one, mul_one] at h2
  have h4 : (1 - 2 * (-(1 / 2)) : ℝ) = 2 := by norm_num
  rw [h4] at h2
  exact pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h2

/-- Let `Z` be a standard normal vector in `ℝ^n`, and `A` a symmetric `n × n` matrix. Then
`ZᵀAZ ∼ χ²(r)` if and only if `A² = A` and `rank A = r`. -/
@[book "thm:nlm-idempotent-chi-squared"]
theorem nlm_idempotent_chi_squared {Z : Ω → Fin n → ℝ} (hZ : P.map Z = sdistStdNormal n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) (r : ℕ) :
    P.map (fun ω => Z ω ⬝ᵥ (A *ᵥ Z ω)) = sdistChiSq r ↔ A * A = A ∧ A.rank = r := by
  have h := sdist_std_of_map hZ
  constructor
  · intro hl
    obtain ⟨U, d, h1, h2, -, h4⟩ := sdist_spectral hA
    have hW : SdistStd P fun ω => Uᵀ *ᵥ Z ω := h.orth (by rw [transpose_transpose, h1])
    have hq : ∀ z : Fin n → ℝ, z ⬝ᵥ (A *ᵥ z) = ∑ i, d i * (Uᵀ *ᵥ z) i ^ 2 := fun z => by
      rw [h2, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      simp only [dotProduct, mulVec_diagonal]
      exact sum_congr rfl fun i _ => by ring
    have hle : ∀ i, |d i| ≤ 1 + ∑ i, |d i| := fun i => by
      have := single_le_sum (f := fun i => |d i|) (fun i _ => abs_nonneg (d i)) (mem_univ i)
      linarith
    have hD : 0 < 1 + ∑ i, |d i| := by
      have : 0 ≤ ∑ i, |d i| := sum_nonneg fun i _ => abs_nonneg _
      linarith
    have hb : ∀ t, 0 < t → t < 1 / (2 * (1 + ∑ i, |d i|)) → ∀ x, |x| ≤ 1 + ∑ i, |d i| →
        t * x < 1 / 2 := fun t ht ht' x hx => by
      rw [lt_div_iff₀ (by linarith)] at ht'
      nlinarith [le_abs_self x, mul_le_mul_of_nonneg_left (le_trans (le_abs_self x) hx) ht.le]
    have hone : |(1 : ℝ)| ≤ 1 + ∑ i, |d i| := by
      have : 0 ≤ ∑ i, |d i| := sum_nonneg fun i _ => abs_nonneg _
      rw [abs_one]
      linarith
    have key := nlm_prod_eq (d := d) (r := r) (δ := 1 / (2 * (1 + ∑ i, |d i|))) (by positivity)
      fun t ht ht' => by
        have hdi : ∀ i, t * d i < 1 / 2 := fun i => hb t ht ht' _ (hle i)
        have ht1 : t < 1 / 2 := by simpa using hb t ht ht' 1 hone
        have hm1 : Measurable fun w : Fin n → ℝ => Real.exp (t * ∑ i, d i * w i ^ 2) := by
          fun_prop
        have e1 : ∫ ω, Real.exp (t * (Z ω ⬝ᵥ (A *ᵥ Z ω))) ∂P =
            ∏ i, (√(1 - 2 * (t * d i)))⁻¹ := by
          simp only [hq]
          rw [← sdist_integral_exp_quad hdi, ← hW.law,
            integral_map hW.aemeas hm1.aestronglyMeasurable]
        have e2 : ∫ ω, Real.exp (t * (Z ω ⬝ᵥ (A *ᵥ Z ω))) ∂P = (√(1 - 2 * t))⁻¹ ^ r := by
          rw [← sdist_chiSq_integral_exp r ht1, ← hl, integral_map (h.quad_aemeas A)
            (Continuous.aestronglyMeasurable (by fun_prop))]
        have e3 := congrArg (fun x : ℝ => x⁻¹ ^ 2) (e1.symm.trans e2)
        rw [← prod_inv_distrib, ← prod_pow] at e3
        simp only [inv_pow, inv_inv] at e3
        rw [← pow_mul, mul_comm r 2, pow_mul, Real.sq_sqrt (by linarith)] at e3
        rw [← e3]
        refine prod_congr rfl fun i _ => ?_
        rw [Real.sq_sqrt (by linarith [hdi i])]
    refine ⟨?_, h4.trans key.2⟩
    have h5 : diagonal d * diagonal d = diagonal d := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      rcases key.1 i with h | h <;> simp [h]
    calc A * A = U * diagonal d * (Uᵀ * U) * diagonal d * Uᵀ := by
          rw [h2]
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal d * diagonal d) * Uᵀ := by
          rw [h1, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = A := by rw [h5, ← h2]
  · rintro ⟨hi, hr⟩
    exact h.quad_law hA hi (by rw [sdist_proj_trace hA hi, hr])

/-- If `∑ A_i = I_n` and `∑ rank A_i = n`, then `A_i A_j = 0` for `i ≠ j` and `A_i² = A_i`. -/
theorem nlm_cochran_mul {k : ℕ} {A : Fin k → Matrix (Fin n) (Fin n) ℝ} (h1 : ∑ i, A i = 1)
    (hr : ∑ i, (A i).rank = n) (i j : Fin k) : A i * A j = if i = j then A j else 0 := by
  let L : (∀ i, LinearMap.range (A i).mulVecLin) →ₗ[ℝ] (Fin n → ℝ) :=
    ∑ i, (LinearMap.range (A i).mulVecLin).subtype ∘ₗ LinearMap.proj i
  have hL : ∀ f, L f = ∑ i, (f i : Fin n → ℝ) := fun f => by
    simp [L]
  have hs : ∀ v, ∑ i, A i *ᵥ v = v := fun v => by rw [← sum_mulVec, h1, one_mulVec]
  have hsurj : Function.Surjective L := fun v =>
    ⟨fun i => ⟨A i *ᵥ v, v, rfl⟩, by rw [hL]; exact hs v⟩
  have hd : Module.finrank ℝ (∀ i, LinearMap.range (A i).mulVecLin) =
      Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_pi_fintype, Module.finrank_fin_fun]
    exact hr
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hsurj
  have key : ∀ v, A i *ᵥ (A j *ᵥ v) = if i = j then A j *ᵥ v else 0 := fun v => by
    have h2 : (fun i => ⟨A i *ᵥ (A j *ᵥ v), _, rfl⟩ : ∀ i, LinearMap.range (A i).mulVecLin) =
        Pi.single j ⟨A j *ᵥ v, v, rfl⟩ := by
      refine hinj ?_
      have h6 : ∑ i, ((Pi.single j ⟨A j *ᵥ v, v, rfl⟩ :
          ∀ i, LinearMap.range (A i).mulVecLin) i : Fin n → ℝ) = A j *ᵥ v := by
        refine (sum_eq_single j (fun b _ hb => ?_) fun hb => (hb (mem_univ j)).elim).trans ?_
        · have h7 : (Pi.single j (⟨A j *ᵥ v, v, rfl⟩ : LinearMap.range (A j).mulVecLin) :
              ∀ i, LinearMap.range (A i).mulVecLin) b = 0 := Pi.single_eq_of_ne hb _
          exact congrArg Subtype.val h7
        · have h7 : (Pi.single j (⟨A j *ᵥ v, v, rfl⟩ : LinearMap.range (A j).mulVecLin) :
              ∀ i, LinearMap.range (A i).mulVecLin) j = ⟨A j *ᵥ v, v, rfl⟩ := Pi.single_eq_same _ _
          exact congrArg Subtype.val h7
      rw [hL, hL, h6]
      exact hs _
    have h3 := congrArg Subtype.val (congrFun h2 i)
    split_ifs with hij
    · subst hij
      rwa [Pi.single_eq_same] at h3
    · rwa [Pi.single_eq_of_ne hij] at h3
  refine ext_of_mulVec_single fun l => ?_
  rw [← mulVec_mulVec, key]
  split_ifs <;> simp

/-- Let `Z` be a standard normal vector in `ℝ^n`, and let `A_1, ..., A_k` be symmetric `n × n`
matrices with `A_1 + A_2 + ⋯ + A_k = I_n` and `r_i = rank A_i`. If `r_1 + r_2 + ⋯ + r_k = n`,
then:

1. each `A_i` satisfies `A_i² = A_i`, and `A_i A_j = 0` for `i ≠ j`;
2. the forms `Q_i = ZᵀA_iZ` are independent, and `Q_i ∼ χ²(r_i)`.

Conversely, if every `A_i` satisfies `A_i² = A_i`, then `r_1 + ⋯ + r_k = n`. -/
@[book "thm:nlm-cochran"]
theorem nlm_cochran {Z : Ω → Fin n → ℝ} (hZ : P.map Z = sdistStdNormal n) {k : ℕ}
    {A : Fin k → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i)ᵀ = A i) (h1 : ∑ i, A i = 1) :
    (∑ i, (A i).rank = n → ((∀ i, A i * A i = A i) ∧ ∀ i j, i ≠ j → A i * A j = 0) ∧
      iIndepFun (fun i ω => Z ω ⬝ᵥ (A i *ᵥ Z ω)) P ∧
      ∀ i, P.map (fun ω => Z ω ⬝ᵥ (A i *ᵥ Z ω)) = sdistChiSq (A i).rank) ∧
    ((∀ i, A i * A i = A i) → ∑ i, (A i).rank = n) := by
  have h := sdist_std_of_map hZ
  refine ⟨fun hr => ?_, fun hi => ?_⟩
  · have h2 := nlm_cochran_mul h1 hr
    have h3 : ∀ i, A i * A i = A i := fun i => by rw [h2, ite_eq_left rfl]
    have h4 : ∀ i j, i ≠ j → A i * A j = 0 := fun i j hij => by rw [h2, ite_eq_right hij]
    refine ⟨⟨h3, h4⟩, ?_, fun i => h.quad_law (hA i) (h3 i) (sdist_proj_trace (hA i) (h3 i))⟩
    have h5 := (h.iIndep_mulVec A fun s t hst => by rw [hA, h4 s t hst]).comp
      (fun _ w => w ⬝ᵥ w) fun _ => by
        simp only [dotProduct]
        fun_prop
    have e : (fun i ω => Z ω ⬝ᵥ (A i *ᵥ Z ω)) =
        fun i => (fun w => w ⬝ᵥ w) ∘ fun ω => A i *ᵥ Z ω := by
      funext i ω
      exact sdist_quad_eq (hA i) (h3 i) _
    rw [e]
    exact h5
  · have h2 : ((∑ i, (A i).rank : ℕ) : ℝ) = n := by
      rw [Nat.cast_sum, ← sum_congr rfl fun i _ => sdist_proj_trace (hA i) (hi i), ← trace_sum,
        h1, trace_one, Fintype.card_fin]
    exact_mod_cast h2

end Quadratic

/-! ### The noncentral chi-squared law -/

section Noncentral

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]

/-- A reflection takes `μ` to any vector `ν` of the same length. -/
theorem nlm_reflection {r : ℕ} {μ ν : Fin r → ℝ} (h : μ ⬝ᵥ μ = ν ⬝ᵥ ν) :
    ∃ Q : Matrix (Fin r) (Fin r) ℝ, Q * Qᵀ = 1 ∧ Q *ᵥ μ = ν := by
  by_cases hμ : μ = ν
  · exact ⟨1, by rw [transpose_one, Matrix.one_mul], by rw [one_mulVec, hμ]⟩
  obtain ⟨w, hw⟩ : ∃ w, w = μ - ν := ⟨_, rfl⟩
  have h0 : w ⬝ᵥ w ≠ 0 := fun h1 => hμ (by
    rw [dotProduct_self_eq_zero, hw] at h1
    exact sub_eq_zero.1 h1)
  have h2 : w ⬝ᵥ w = 2 * (w ⬝ᵥ μ) := by
    rw [hw]
    simp only [sub_dotProduct, dotProduct_sub]
    rw [dotProduct_comm ν μ]
    linarith
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Fin r) (Fin r) ℝ, V = Matrix.of fun i j => w i * w j :=
    ⟨_, rfl⟩
  have hT : Vᵀ = V := by
    rw [hV]
    ext i j
    exact mul_comm _ _
  have hVV : V * V = (w ⬝ᵥ w) • V := by
    rw [hV]
    ext i j
    simp only [Matrix.mul_apply, of_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, sum_mul]
    exact sum_congr rfl fun k _ => by ring
  have hVμ : V *ᵥ μ = (w ⬝ᵥ μ) • w := by
    rw [hV]
    funext i
    simp only [mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
    exact sum_congr rfl fun k _ => by ring
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 / (w ⬝ᵥ w) := ⟨_, rfl⟩
  have hc1 : c * (w ⬝ᵥ w) = 2 := by rw [hc, div_mul_cancel₀ _ h0]
  have hc2 : c * (w ⬝ᵥ μ) = 1 := by
    rw [h2] at hc1
    linarith
  have hc3 : c * c * (w ⬝ᵥ w) = c + c := by
    rw [mul_assoc, hc1]
    ring
  refine ⟨1 - c • V, ?_, ?_⟩
  · rw [transpose_sub, transpose_one, transpose_smul, hT, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, smul_mul_smul_comm, hVV, smul_smul, hc3, add_smul]
    abel
  · rw [sub_mulVec, one_mulVec, smul_mulVec, hVμ, smul_smul, hc2, one_smul, hw, sub_sub_cancel]

/-- The law of `‖μ + Z‖²` for a standard normal vector `Z`. -/
theorem SdistStd.nc_law {r : ℕ} {Z : Ω → Fin r → ℝ} (h : SdistStd P Z) (μ : Fin r → ℝ) :
    P.map (fun ω => (μ + Z ω) ⬝ᵥ (μ + Z ω)) = nlmNcChiSqOf μ := by
  have h0 := Measure.pi_map_pi (μ := fun _ : Fin r => gaussianReal 0 1)
    (f := fun i x => μ i + x) fun i => by fun_prop
  simp only [gaussianReal_map_const_add, zero_add] at h0
  have h1 : Measurable fun y : Fin r → ℝ => ∑ i, y i ^ 2 := by fun_prop
  have h2 : Measurable fun (z : Fin r → ℝ) i => μ i + z i := by fun_prop
  rw [nlmNcChiSqOf, ← h0, ← h.law, Measure.map_map h1 h2,
    AEMeasurable.map_map_of_aemeasurable (h1.comp h2).aemeasurable h.aemeas]
  congr 1
  funext ω
  simp only [Function.comp_apply, dotProduct, Pi.add_apply, sq]

/-- The law of `‖Y‖²` for `Y ∼ N_r(μ, I_r)` depends on `μ` only through `‖μ‖²`. -/
theorem nlm_nc_eq {r : ℕ} {μ ν : Fin r → ℝ} (h : μ ⬝ᵥ μ = ν ⬝ᵥ ν) :
    nlmNcChiSqOf μ = nlmNcChiSqOf ν := by
  obtain ⟨Q, hQ, hQμ⟩ := nlm_reflection h
  have hQ' : Qᵀ * Q = 1 := mul_eq_one_comm.1 hQ
  have hZ := sdist_std_id r
  have key : ∀ v, (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v := fun v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ', one_mulVec]
  rw [← hZ.nc_law μ, ← (hZ.orth hQ).nc_law ν]
  congr 1
  funext z
  rw [← hQμ, ← mulVec_add, key]

/-- The law of `‖Y‖²` depends on `μ` only through `λ = ‖μ‖²`, so it is `χ²(r, λ)` for every `μ`
with `‖μ‖² = λ`. -/
theorem nlm_nc_param {r : ℕ} {μ : Fin r → ℝ} {lam : ℝ≥0} (h : μ ⬝ᵥ μ = lam) :
    nlmNcChiSqOf μ = nlmNcChiSq r lam := by
  refine nlm_nc_eq ?_
  cases r with
  | zero => simp [dotProduct]
  | succ r =>
    rw [h, dotProduct, Fin.sum_univ_succ]
    simp only [Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false, mul_zero,
      sum_const_zero, add_zero]
    exact (Real.mul_self_sqrt lam.2).symm

instance {r : ℕ} (μ : Fin r → ℝ) : IsProbabilityMeasure (nlmNcChiSqOf μ) := by
  have h : Measurable fun y : Fin r → ℝ => ∑ i, y i ^ 2 := by fun_prop
  unfold nlmNcChiSqOf
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 inferInstance

instance (r : ℕ) (lam : ℝ≥0) : IsProbabilityMeasure (nlmNcChiSq r lam) := by
  unfold nlmNcChiSq
  infer_instance

theorem nlm_nc_zero (r : ℕ) : nlmNcChiSq r 0 = sdistChiSq r := by
  rw [← nlm_nc_param (μ := 0) (by simp)]
  rfl

theorem nlm_ncF_zero (q m : ℕ) : nlmNcF q m 0 = sdistF q m := by
  rw [nlmNcF, nlm_nc_zero, sdistF]

/-- If `A` is a projection matrix of trace `r` and `Z` is standard normal, then
`(m + Z)ᵀA(m + Z) ∼ χ²(r, mᵀAm)`. -/
theorem SdistStd.nc_quad {Z : Ω → ι → ℝ} (h : SdistStd P Z) {A : Matrix ι ι ℝ} (hs : Aᵀ = A)
    (hi : A * A = A) {r : ℕ} (ht : A.trace = r) (m : ι → ℝ) :
    P.map (fun ω => (m + Z ω) ⬝ᵥ (A *ᵥ (m + Z ω))) =
      nlmNcChiSq r (m ⬝ᵥ (A *ᵥ m)).toNNReal := by
  obtain ⟨V, h1, h2⟩ := sdist_proj_half hs hi ht
  have hq : ∀ v : ι → ℝ, v ⬝ᵥ (A *ᵥ v) = (V *ᵥ v) ⬝ᵥ (V *ᵥ v) := fun v => by
    rw [← h2, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h0 : 0 ≤ (V *ᵥ m) ⬝ᵥ (V *ᵥ m) := by
    simp only [dotProduct]
    exact sum_nonneg fun i _ => mul_self_nonneg _
  simp only [hq]
  simp only [mulVec_add]
  rw [(h.orth h1).nc_law (V *ᵥ m)]
  refine nlm_nc_param ?_
  rw [Real.coe_toNNReal _ h0]

/-- If `A` and `B` are projection matrices of traces `q` and `m` with `A B = 0`, then the law of
`((w + Z)ᵀA(w + Z) / q) / (ZᵀBZ / m)` is `F(q, m, wᵀAw)`. -/
theorem SdistStd.ncF_law {Z : Ω → ι → ℝ} (h : SdistStd P Z) {A B : Matrix ι ι ℝ}
    (hsA : Aᵀ = A) (hiA : A * A = A) (hsB : Bᵀ = B) (hiB : B * B = B) (hAB : A * B = 0)
    {q m : ℕ} (hq : A.trace = q) (hm : B.trace = m) (w : ι → ℝ) :
    P.map (fun ω => (w + Z ω) ⬝ᵥ (A *ᵥ (w + Z ω)) / q / (Z ω ⬝ᵥ (B *ᵥ Z ω) / m)) =
      nlmNcF q m (w ⬝ᵥ (A *ᵥ w)).toNNReal := by
  have := h.prob
  have hd : ∀ u : ι → ℝ, Measurable fun v : ι → ℝ => (u + v) ⬝ᵥ (u + v) := fun u => by
    simp only [dotProduct]
    fun_prop
  have hz : Measurable fun v : ι → ℝ => v ⬝ᵥ v := by
    simp only [dotProduct]
    fun_prop
  have h1 : IndepFun (fun ω => (w + Z ω) ⬝ᵥ (A *ᵥ (w + Z ω)))
      (fun ω => Z ω ⬝ᵥ (B *ᵥ Z ω)) P := by
    have q1 : (fun ω => (w + Z ω) ⬝ᵥ (A *ᵥ (w + Z ω))) =
        fun ω => (A *ᵥ w + A *ᵥ Z ω) ⬝ᵥ (A *ᵥ w + A *ᵥ Z ω) := funext fun ω => by
      rw [sdist_quad_eq hsA hiA, mulVec_add]
    have q2 : (fun ω => Z ω ⬝ᵥ (B *ᵥ Z ω)) = fun ω => (B *ᵥ Z ω) ⬝ᵥ (B *ᵥ Z ω) :=
      funext fun ω => sdist_quad_eq hsB hiB _
    rw [q1, q2]
    exact (h.indep (by rw [hsB, hAB])).comp (hd (A *ᵥ w)) hz
  have h2 : AEMeasurable (fun ω => (w + Z ω) ⬝ᵥ (A *ᵥ (w + Z ω))) P := by
    have h3 : Measurable fun v : ι → ℝ => (w + v) ⬝ᵥ (A *ᵥ (w + v)) := by
      simp only [dotProduct, mulVec]
      fun_prop
    exact h3.comp_aemeasurable h.aemeas
  have h5 := (indepFun_iff_map_prod_eq_prod_map_map h2 (h.quad_aemeas B)).1 h1
  have h6 : Measurable fun x : ℝ × ℝ => x.1 / q / (x.2 / m) := by fun_prop
  rw [nlmNcF, ← h.nc_quad hsA hiA hq w, ← h.quad_law hsB hiB hm, ← h5,
    AEMeasurable.map_map_of_aemeasurable h6.aemeasurable (h2.prodMk (h.quad_aemeas B))]
  rfl

/-- The event with the exact probability `1 - α` behind each confidence ellipsoid. -/
theorem SdistStd.f_cover {Z : Ω → ι → ℝ} (h : SdistStd P Z) {A B : Matrix ι ι ℝ}
    (hsA : Aᵀ = A) (hiA : A * A = A) (hsB : Bᵀ = B) (hiB : B * B = B) (hAB : A * B = 0)
    {q m : ℕ} (hq : A.trace = q) (hm : B.trace = m) (hq0 : 0 < q) (hm0 : 0 < m) {f α : ℝ}
    (hf : (sdistF q m).real (Set.Ioi f) = α) :
    P.real {ω | Z ω ⬝ᵥ (A *ᵥ Z ω) ≤ q * (Z ω ⬝ᵥ (B *ᵥ Z ω) / m) * f} = 1 - α := by
  have h1 : AEMeasurable (fun ω => Z ω ⬝ᵥ (A *ᵥ Z ω) / q / (Z ω ⬝ᵥ (B *ᵥ Z ω) / m)) P :=
    ((h.quad_aemeas A).div_const _).div ((h.quad_aemeas B).div_const _)
  have h2 := h.f_law hsA hiA hsB hiB hAB hq hm
  have := h.prob
  have h3 : IsProbabilityMeasure (sdistF q m) := by
    rw [← h2]
    exact (Measure.isProbabilityMeasure_map_iff h1).2 inferInstance
  have h4 := probReal_compl_eq_one_sub (μ := sdistF q m) (measurableSet_Ioi (a := f))
  rw [hf, Set.compl_Ioi, ← h2, measureReal_def,
    Measure.map_apply_of_aemeasurable h1 measurableSet_Iic, ← measureReal_def] at h4
  rw [← h4]
  refine measureReal_congr ?_
  filter_upwards [h.quad_pos hsB hiB hm0 hm] with ω hω
  have h5 : 0 < Z ω ⬝ᵥ (B *ᵥ Z ω) / m := div_pos hω (Nat.cast_pos.2 hm0)
  have h6 : (0 : ℝ) < q := Nat.cast_pos.2 hq0
  change Z ω ⬝ᵥ (A *ᵥ Z ω) ≤ q * (Z ω ⬝ᵥ (B *ᵥ Z ω) / m) * f ↔
    Z ω ⬝ᵥ (A *ᵥ Z ω) / q / (Z ω ⬝ᵥ (B *ᵥ Z ω) / m) ∈ Set.Iic f
  rw [Set.mem_Iic, div_le_iff₀ h5, div_le_iff₀ h6]
  exact iff_of_eq (by ring_nf)

end Noncentral

/-! ### The projection onto the row space of a matrix -/

section RowProj

variable {q : ℕ} {K : Matrix (Fin q) (Fin n) ℝ}

/-- The matrix `Kᵀ (K Kᵀ)⁻¹ K`, the projection onto the row space of `K`. -/
def nlmRowProj (K : Matrix (Fin q) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Kᵀ * (K * Kᵀ)⁻¹ * K

theorem nlm_rowProj_transpose : (nlmRowProj K)ᵀ = nlmRowProj K := by
  rw [nlmRowProj, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem nlm_rowProj_mul_self (hK : IsUnit (K * Kᵀ).det) :
    nlmRowProj K * nlmRowProj K = nlmRowProj K := by
  calc Kᵀ * (K * Kᵀ)⁻¹ * K * (Kᵀ * (K * Kᵀ)⁻¹ * K)
      = Kᵀ * ((K * Kᵀ)⁻¹ * (K * Kᵀ)) * (K * Kᵀ)⁻¹ * K := by simp only [Matrix.mul_assoc]
    _ = Kᵀ * (K * Kᵀ)⁻¹ * K := by rw [nonsing_inv_mul _ hK, Matrix.mul_one]

theorem nlm_rowProj_trace (hK : IsUnit (K * Kᵀ).det) : (nlmRowProj K).trace = q := by
  rw [nlmRowProj, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul _ hK,
    trace_one, Fintype.card_fin]

theorem nlm_rowProj_quad (z : Fin n → ℝ) :
    z ⬝ᵥ (nlmRowProj K *ᵥ z) = (K *ᵥ z) ⬝ᵥ ((K * Kᵀ)⁻¹ *ᵥ (K *ᵥ z)) := by
  rw [nlmRowProj, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem nlm_proj_le {A : Matrix (Fin n) (Fin n) ℝ} (hs : Aᵀ = A) (hi : A * A = A)
    (z : Fin n → ℝ) : z ⬝ᵥ (A *ᵥ z) ≤ z ⬝ᵥ z := by
  have h1 : 0 ≤ (z - A *ᵥ z) ⬝ᵥ (z - A *ᵥ z) := sum_nonneg fun i _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, ← sdist_quad_eq hs hi,
    dotProduct_comm (A *ᵥ z) z] at h1
  linarith

end RowProj

/-! ### The `F` test -/

section FTest

variable {q : ℕ} {C : Matrix (Fin q) (Fin p) ℝ}

/-- The residual sum of squares `RSS₀` of the reduced model, the smallest value of
`‖y - X b‖²` over the vectors `b` with `C b = 0`. -/
def nlmRss0 (X : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin q) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  ⨅ b : {b : Fin p → ℝ // C *ᵥ b = 0}, olsS X y b

/-- The statistic `F = ((RSS₀ - RSS)/q) / (RSS/(n - p))`. -/
def nlmF (X : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin q) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  (nlmRss0 X C y - olsRss X y) / q / (olsRss X y / ((n : ℝ) - p))

theorem ols_beta_g (y : Fin n → ℝ) : olsBeta X y = olsG X *ᵥ y := by
  rw [olsBeta, olsG, mulVec_mulVec]

theorem nlm_k_mul_transpose (hu : IsUnit (Xᵀ * X).det) :
    C * olsG X * (C * olsG X)ᵀ = C * (Xᵀ * X)⁻¹ * Cᵀ := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (olsG X), ols_g_mul_transpose hu,
    ← Matrix.mul_assoc]

theorem ols_g_mul_x (hu : IsUnit (Xᵀ * X).det) : olsG X * X = 1 := by
  rw [olsG, Matrix.mul_assoc, nonsing_inv_mul _ hu]

theorem nlm_k_mul_x (hu : IsUnit (Xᵀ * X).det) : C * olsG X * X = C := by
  rw [Matrix.mul_assoc, ols_g_mul_x hu, Matrix.mul_one]

/-- If `C` has rank `q`, then `M = C (XᵀX)⁻¹ Cᵀ` is invertible. -/
theorem nlm_k_isUnit (hu : IsUnit (Xᵀ * X).det) (hC : C.rank = q) :
    IsUnit (C * olsG X * (C * olsG X)ᵀ).det := by
  have hr : (C * olsG X)ᵀ.rank = q := by
    rw [rank_transpose]
    refine le_antisymm (rank_le_height _) ?_
    have h1 := rank_mul_le_left (C * olsG X) X
    rwa [nlm_k_mul_x hu, hC] at h1
  have h2 := ols_isUnit hr
  rwa [transpose_transpose] at h2

theorem nlm_resid_k (hu : IsUnit (Xᵀ * X).det) : (1 - olsHat X) * (C * olsG X)ᵀ = 0 := by
  rw [transpose_mul, ← Matrix.mul_assoc, ols_proj_mul_g hu, Matrix.zero_mul]

theorem nlm_rowProj_resid (hu : IsUnit (Xᵀ * X).det) :
    nlmRowProj (C * olsG X) * (1 - olsHat X) = 0 := by
  have h1 := congrArg transpose (nlm_resid_k (C := C) hu)
  rw [transpose_mul, transpose_transpose, ols_proj_transpose, transpose_zero] at h1
  rw [nlmRowProj, Matrix.mul_assoc, h1, Matrix.mul_zero]

/-- `RSS₀ = RSS + (Cβ̂)ᵀ M⁻¹ (Cβ̂)`, and `RSS₀` is the value at a vector `b₀` with `C b₀ = 0`. -/
theorem nlm_rss0_eq (hu : IsUnit (Xᵀ * X).det) (hC : C.rank = q) (y : Fin n → ℝ) :
    nlmRss0 X C y = olsRss X y + (C *ᵥ olsBeta X y) ⬝ᵥ
      ((C * (Xᵀ * X)⁻¹ * Cᵀ)⁻¹ *ᵥ (C *ᵥ olsBeta X y)) ∧
    ∃ b₀ : Fin p → ℝ, C *ᵥ b₀ = 0 ∧ olsS X y b₀ = nlmRss0 X C y := by
  have hK := nlm_k_isUnit hu hC
  rw [← nlm_k_mul_transpose hu]
  obtain ⟨K, hKd⟩ : ∃ K, K = C * olsG X := ⟨_, rfl⟩
  have hKX : K * X = C := by rw [hKd, nlm_k_mul_x hu]
  have hKr : (1 - olsHat X) * Kᵀ = 0 := by rw [hKd, nlm_resid_k hu]
  rw [← hKd] at hK ⊢
  obtain ⟨u, hud⟩ : ∃ u, u = C *ᵥ olsBeta X y := ⟨_, rfl⟩
  rw [← hud]
  have e0 : olsS X y (olsBeta X y) = olsRss X y := rfl
  have hle : ∀ b : {b : Fin p → ℝ // C *ᵥ b = 0},
      olsRss X y + u ⬝ᵥ ((K * Kᵀ)⁻¹ *ᵥ u) ≤ olsS X y b := fun b => by
    have h1 : K *ᵥ (X *ᵥ ((b : Fin p → ℝ) - olsBeta X y)) = -u := by
      rw [mulVec_mulVec, hKX, mulVec_sub, b.2, zero_sub, hud]
    have h2 := nlm_proj_le (nlm_rowProj_transpose (K := K)) (nlm_rowProj_mul_self hK)
      (X *ᵥ ((b : Fin p → ℝ) - olsBeta X y))
    rw [nlm_rowProj_quad, h1, mulVec_neg, neg_dotProduct_neg] at h2
    rw [ols_s_split hu y b, e0]
    linarith
  obtain ⟨v, hv⟩ : ∃ v, v = (K * Kᵀ)⁻¹ *ᵥ u := ⟨_, rfl⟩
  have hv1 : (K * Kᵀ) *ᵥ v = u := by
    rw [hv, mulVec_mulVec, mul_nonsing_inv _ hK, one_mulVec]
  have hb : C *ᵥ (olsBeta X y - olsG X *ᵥ (Kᵀ *ᵥ v)) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, ← hKd, mulVec_mulVec, hv1, hud, sub_self]
  have hX : X *ᵥ (olsG X *ᵥ (Kᵀ *ᵥ v)) = Kᵀ *ᵥ v := by
    have h1 : X * olsG X = olsHat X := by rw [olsG, olsHat, Matrix.mul_assoc]
    have h2 : olsHat X * Kᵀ = Kᵀ := by
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hKr
      exact hKr.symm
    rw [mulVec_mulVec, h1, mulVec_mulVec, h2]
  have hval : olsS X y (olsBeta X y - olsG X *ᵥ (Kᵀ *ᵥ v)) =
      olsRss X y + u ⬝ᵥ ((K * Kᵀ)⁻¹ *ᵥ u) := by
    have h1 : olsBeta X y - olsG X *ᵥ (Kᵀ *ᵥ v) - olsBeta X y = -(olsG X *ᵥ (Kᵀ *ᵥ v)) := by
      abel
    rw [ols_s_split hu y, e0, h1, mulVec_neg, hX, neg_dotProduct_neg, dotProduct_mulVec,
      vecMul_transpose, mulVec_mulVec, hv1, ← hv]
  have heq : nlmRss0 X C y = olsRss X y + u ⬝ᵥ ((K * Kᵀ)⁻¹ *ᵥ u) := by
    have : Nonempty {b : Fin p → ℝ // C *ᵥ b = 0} := ⟨⟨_, hb⟩⟩
    refine le_antisymm ?_ (le_ciInf hle)
    rw [← hval]
    exact ciInf_le (f := fun b : {b : Fin p → ℝ // C *ᵥ b = 0} => olsS X y b)
      ⟨_, Set.forall_mem_range.2 hle⟩ ⟨_, hb⟩
  exact ⟨heq, _, hb, hval.trans heq.symm⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Fin n → ℝ} {β : Fin p → ℝ}
  {σ2 : ℝ}

theorem nlm_k_err (hu : IsUnit (Xᵀ * X).det) {y z : Fin n → ℝ} (h : y = X *ᵥ β + √σ2 • z) :
    C *ᵥ olsBeta X y - C *ᵥ β = √σ2 • ((C * olsG X) *ᵥ z) := by
  rw [ols_beta_g, h, mulVec_add, mulVec_mulVec, ols_g_mul_x hu, one_mulVec, mulVec_add,
    add_sub_cancel_left, mulVec_smul, mulVec_smul, mulVec_mulVec]

theorem nlm_rss_nonneg (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : 0 ≤ olsRss X y := by
  simp only [olsRss, dotProduct]
  exact sum_nonneg fun i _ => mul_self_nonneg _

theorem nlm_smul_quad (hσ : 0 < σ2) (M : Matrix (Fin q) (Fin q) ℝ) (u : Fin q → ℝ) :
    (√σ2 • u) ⬝ᵥ (M *ᵥ (√σ2 • u)) = σ2 * (u ⬝ᵥ (M *ᵥ u)) := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.mul_self_sqrt hσ.le]

theorem nlm_f_eq (hu : IsUnit (Xᵀ * X).det) (hC : C.rank = q) (hpn : p < n) (hσ : 0 < σ2)
    {y z w : Fin n → ℝ} (h : y = X *ᵥ β + √σ2 • z) (hw : X *ᵥ β = √σ2 • w) :
    nlmF X C y = (w + z) ⬝ᵥ (nlmRowProj (C * olsG X) *ᵥ (w + z)) / q /
      (z ⬝ᵥ ((1 - olsHat X) *ᵥ z) / (n - p : ℕ)) := by
  have h1 : olsErr X β y = √σ2 • z := by rw [olsErr, h, add_sub_cancel_left]
  have h2 : C *ᵥ olsBeta X y = √σ2 • ((C * olsG X) *ᵥ (w + z)) := by
    rw [ols_beta_g, mulVec_mulVec, h, hw, ← smul_add, mulVec_smul]
  rw [nlmF, (nlm_rss0_eq hu hC y).1, add_sub_cancel_left, h2, nlm_smul_quad hσ,
    ← nlm_k_mul_transpose hu, ← nlm_rowProj_quad, ols_rss_err hu hσ h1, Nat.cast_sub hpn.le,
    mul_div_assoc, mul_div_assoc σ2 (z ⬝ᵥ _), mul_div_mul_left _ _ hσ.ne']

/-- In the normal linear model, let `H₀ : Cβ = 0` be a general linear hypothesis with `q`
constraints.

1. `RSS₀ - RSS = (Cβ̂)ᵀM⁻¹(Cβ̂)`.
2. The statistic `F = ((RSS₀ - RSS)/q)/(RSS/(n - p))` has the law `F(q, n - p, λ)`, with the
noncentrality `λ = (1/σ²)(Cβ)ᵀM⁻¹(Cβ)`.
3. Under `H₀`, `λ = 0` and `F ∼ F(q, n - p)`. The test that rejects `H₀` when
`F > F_{q, n-p, α}` has the level `α`, and its power is `P(F(q, n - p, λ) > F_{q, n-p, α})`.

In Lean: `M = C (XᵀX)⁻¹ Cᵀ`, and the upper point `F_{q, n-p, α}` is a number `f` with
`P(F > f) = α` for `F ∼ F(q, n - p)`. -/
@[book "thm:nlm-f-test"]
theorem nlm_f_test (h : NlmModel P X Y β σ2) (hC : NlmLinearHyp C) {lam : ℝ}
    (hl : lam = (C *ᵥ β) ⬝ᵥ ((C * (Xᵀ * X)⁻¹ * Cᵀ)⁻¹ *ᵥ (C *ᵥ β)) / σ2) :
    (∀ y, nlmRss0 X C y - olsRss X y =
      (C *ᵥ olsBeta X y) ⬝ᵥ ((C * (Xᵀ * X)⁻¹ * Cᵀ)⁻¹ *ᵥ (C *ᵥ olsBeta X y))) ∧
    P.map (fun ω => nlmF X C (Y ω)) = nlmNcF q (n - p) lam.toNNReal ∧
    (NlmH0 C β → lam = 0 ∧ P.map (fun ω => nlmF X C (Y ω)) = sdistF q (n - p)) ∧
    ∀ f α : ℝ, (sdistF q (n - p)).real (Set.Ioi f) = α →
      (NlmH0 C β → P.real {ω | f < nlmF X C (Y ω)} = α) ∧
      P.real {ω | f < nlmF X C (Y ω)} = (nlmNcF q (n - p) lam.toNNReal).real (Set.Ioi f) := by
  have hu := ols_isUnit h.rank_eq
  have hK := nlm_k_isUnit hu hC.1
  have hs : √σ2 ≠ 0 := (Real.sqrt_pos.2 h.pos).ne'
  obtain ⟨Z, hZ, he⟩ := sdist_mvn_iso h.pos h.normal
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, X *ᵥ β = √σ2 • w :=
    ⟨(√σ2)⁻¹ • (X *ᵥ β), by rw [smul_smul, mul_inv_cancel₀ hs, one_smul]⟩
  have hF : ∀ ω, nlmF X C (Y ω) = (w + Z ω) ⬝ᵥ (nlmRowProj (C * olsG X) *ᵥ (w + Z ω)) / q /
      (Z ω ⬝ᵥ ((1 - olsHat X) *ᵥ Z ω) / (n - p : ℕ)) := fun ω =>
    nlm_f_eq hu hC.1 h.lt h.pos (he ω) hw
  have hlam : w ⬝ᵥ (nlmRowProj (C * olsG X) *ᵥ w) = lam := by
    have h1 : C *ᵥ β = √σ2 • ((C * olsG X) *ᵥ w) := by
      rw [← mulVec_smul, ← hw, mulVec_mulVec, nlm_k_mul_x hu]
    rw [hl, h1, nlm_smul_quad h.pos, mul_div_cancel_left₀ _ h.pos.ne', nlm_rowProj_quad,
      nlm_k_mul_transpose hu]
  have hlaw : P.map (fun ω => nlmF X C (Y ω)) = nlmNcF q (n - p) lam.toNNReal := by
    simp only [hF]
    rw [hZ.ncF_law nlm_rowProj_transpose (nlm_rowProj_mul_self hK) ols_proj_transpose
      (ols_proj_mul_self hu) (nlm_rowProj_resid hu) (nlm_rowProj_trace hK)
      (ols_proj_trace hu h.lt), hlam]
  have h0 : NlmH0 C β → lam = 0 ∧ P.map (fun ω => nlmF X C (Y ω)) = sdistF q (n - p) :=
    fun h0 => by
      have h1 : lam = 0 := by
        rw [NlmH0] at h0
        rw [hl, h0, zero_dotProduct, zero_div]
      exact ⟨h1, by rw [hlaw, h1, Real.toNNReal_zero, nlm_ncF_zero]⟩
  have hm : AEMeasurable (fun ω => nlmF X C (Y ω)) P := by
    simp only [hF]
    have h3 : Measurable fun v : Fin n → ℝ =>
        (w + v) ⬝ᵥ (nlmRowProj (C * olsG X) *ᵥ (w + v)) := by
      simp only [dotProduct, mulVec]
      fun_prop
    exact ((h3.comp_aemeasurable hZ.aemeas).div_const _).div ((hZ.quad_aemeas _).div_const _)
  have hP : ∀ f : ℝ, P.real {ω | f < nlmF X C (Y ω)} =
      (P.map fun ω => nlmF X C (Y ω)).real (Set.Ioi f) := fun f => by
    rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hm measurableSet_Ioi]
    rfl
  refine ⟨fun y => ?_, hlaw, h0, fun f α hf => ⟨fun h1 => ?_, ?_⟩⟩
  · rw [(nlm_rss0_eq hu hC.1 y).1, add_sub_cancel_left]
  · rw [hP, (h0 h1).2, hf]
  · rw [hP, hlaw]

/-- For `H₀ : β_j = 0`, the statistic `F` equals `T_j²`, where `T_j = β̂_j / se_j` is the `t`
statistic. The `F` test of `H₀` and the two-sided `t` test of `H₀` reject for the same data.

In Lean: the hypothesis is the matrix `C` with the one row `e_jᵀ`, `se_j = s √c_jj`, and `t` is
the upper point `t_{n-p, α/2}`. Then `t²` is the upper point `F_{1, n-p, α}`, and `F > t²` if and
only if `|T_j| > t`. -/
@[book "cor:nlm-t-test"]
theorem nlm_t_test (hX : X.rank = p) (hpn : p < n) (j : Fin p) {C : Matrix (Fin 1) (Fin p) ℝ}
    (hC : C = Matrix.of fun _ => Pi.single j 1) :
    (∀ y, nlmF X C y =
      (olsBeta X y j / (√(olsS2 X y) * √((Xᵀ * X)⁻¹ j j))) ^ 2) ∧
    ∀ t α : ℝ, α < 1 → (sdistT (n - p)).real (Set.Ioi t) = α / 2 →
      (sdistF 1 (n - p)).real (Set.Ioi (t ^ 2)) = α ∧
      ∀ y, t ^ 2 < nlmF X C y ↔
        t < |olsBeta X y j / (√(olsS2 X y) * √((Xᵀ * X)⁻¹ j j))| := by
  have hu := ols_isUnit hX
  have hv : ∀ v : Fin p → ℝ, (C *ᵥ v) 0 = v j := fun v => by
    rw [hC]
    simp [mulVec]
  have hCr : C.rank = 1 := by
    rw [← rank_transpose]
    refine ols_rank_of_mulVec fun c hc => ?_
    have h1 := congrFun hc j
    ext k
    rw [Subsingleton.elim k 0]
    simpa [hC, mulVec, dotProduct] using h1
  have hK := nlm_k_isUnit hu hCr
  rw [nlm_k_mul_transpose hu] at hK
  obtain ⟨M, hM⟩ : ∃ M, M = C * (Xᵀ * X)⁻¹ * Cᵀ := ⟨_, rfl⟩
  have hM0 : M 0 0 = (Xᵀ * X)⁻¹ j j := by
    rw [hM, hC]
    simp [Matrix.mul_apply, Pi.single_apply, Function.swap]
  rw [← hM] at hK
  have hMi : M⁻¹ 0 0 = ((Xᵀ * X)⁻¹ j j)⁻¹ := by
    have h1 := congrFun (congrFun (nonsing_inv_mul M hK) 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, one_apply_eq, hM0] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hc : 0 ≤ (Xᵀ * X)⁻¹ j j := by
    have h1 := (ols_q_pos hu (a := Pi.single j 1) (by simp)).le
    simpa using h1
  have hs : ∀ y, 0 ≤ olsS2 X y := fun y =>
    div_nonneg (nlm_rss_nonneg X y)
      (sub_nonneg.2 (Nat.cast_le.2 hpn.le))
  have hF : ∀ y, nlmF X C y =
      (olsBeta X y j / (√(olsS2 X y) * √((Xᵀ * X)⁻¹ j j))) ^ 2 := fun y => by
    have h1 : (C *ᵥ olsBeta X y) ⬝ᵥ (M⁻¹ *ᵥ (C *ᵥ olsBeta X y)) =
        olsBeta X y j ^ 2 / (Xᵀ * X)⁻¹ j j := by
      simp only [dotProduct, mulVec, Fin.sum_univ_one] at hv ⊢
      rw [hv, hMi, div_eq_mul_inv]
      ring
    rw [nlmF, (nlm_rss0_eq hu hCr y).1, add_sub_cancel_left, ← hM, h1, div_pow, mul_pow,
      Real.sq_sqrt (hs y), Real.sq_sqrt hc, Nat.cast_one, div_one, div_div, olsS2, mul_comm]
  refine ⟨hF, fun t α hα ht => ⟨(sdist_t_sq (n - p)).2 t α hα ht, fun y => ?_⟩⟩
  rw [hF, sq_lt_sq, abs_of_nonneg (sdist_symm_Icc (sdistT_map_neg _) hα ht).1]

/-! ### Confidence ellipsoids -/

/-- The ellipsoid of `Cβ` has the coverage `1 - α`. -/
theorem nlm_ellipsoid_c (h : NlmModel P X Y β σ2) (hC : NlmLinearHyp C) {f α : ℝ}
    (hf : (sdistF q (n - p)).real (Set.Ioi f) = α) :
    P.real {ω | C *ᵥ β ∈ nlmEllipsoidC X C (Y ω) f} = 1 - α := by
  have hu := ols_isUnit h.rank_eq
  have hK := nlm_k_isUnit hu hC.1
  obtain ⟨Z, hZ, he⟩ := sdist_mvn_iso h.pos h.normal
  rw [← hZ.f_cover nlm_rowProj_transpose (nlm_rowProj_mul_self hK) ols_proj_transpose
    (ols_proj_mul_self hu) (nlm_rowProj_resid hu) (nlm_rowProj_trace hK)
    (ols_proj_trace hu h.lt) (by have := hC.2.1; omega) (Nat.sub_pos_of_lt h.lt) hf]
  congr 1
  ext ω
  have h1 : olsErr X β (Y ω) = √σ2 • Z ω := by rw [olsErr, he, add_sub_cancel_left]
  simp only [nlmEllipsoidC, Set.mem_ofPred_eq]
  rw [nlm_k_err hu (he ω), nlm_smul_quad h.pos, ← nlm_k_mul_transpose hu, ← nlm_rowProj_quad,
    olsS2, ols_rss_err hu h.pos h1, ← Nat.cast_sub h.lt.le]
  have e : (q : ℝ) * (σ2 * (Z ω ⬝ᵥ ((1 - olsHat X) *ᵥ Z ω)) / (n - p : ℕ)) * f =
      σ2 * (q * (Z ω ⬝ᵥ ((1 - olsHat X) *ᵥ Z ω) / (n - p : ℕ)) * f) := by ring
  rw [e, mul_le_mul_iff_right₀ h.pos]

/-- In the normal linear model, `P(β ∈ E_α) = 1 - α` for every `β` and `σ²`. The same holds for
the ellipsoid of `Cβ`.

In Lean: `p ≥ 1`, and the upper points are numbers `f` with `P(F > f) = α`. -/
@[book "prop:nlm-ellipsoid"]
theorem nlm_ellipsoid_coverage (h : NlmModel P X Y β σ2) {α : ℝ} :
    (∀ f, 0 < p → (sdistF p (n - p)).real (Set.Ioi f) = α →
      P.real {ω | β ∈ nlmEllipsoid X (Y ω) f} = 1 - α) ∧
    ∀ f, NlmLinearHyp C → (sdistF q (n - p)).real (Set.Ioi f) = α →
      P.real {ω | C *ᵥ β ∈ nlmEllipsoidC X C (Y ω) f} = 1 - α := by
  refine ⟨fun f hp hf => ?_, fun f hC hf => nlm_ellipsoid_c h hC hf⟩
  have hu := ols_isUnit h.rank_eq
  have h1 : NlmLinearHyp (1 : Matrix (Fin p) (Fin p) ℝ) :=
    ⟨by rw [rank_one, Fintype.card_fin], hp, le_rfl⟩
  rw [← nlm_ellipsoid_c h h1 hf]
  congr 1
  ext ω
  simp only [nlmEllipsoid, nlmEllipsoidC, Set.mem_ofPred_eq, one_mulVec, Matrix.one_mul,
    transpose_one, Matrix.mul_one, nonsing_inv_nonsing_inv _ hu]

theorem nlm_design_quad (d : Fin p → ℝ) : d ⬝ᵥ ((Xᵀ * X) *ᵥ d) = (X *ᵥ d) ⬝ᵥ (X *ᵥ d) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- `dᵀXᵀXd ≤ c` if and only if `|aᵀd| ≤ √c √(aᵀ(XᵀX)⁻¹a)` for every `a`. -/
theorem nlm_shadow_iff (hu : IsUnit (Xᵀ * X).det) {c : ℝ} (hc : 0 ≤ c) (d : Fin p → ℝ) :
    d ⬝ᵥ ((Xᵀ * X) *ᵥ d) ≤ c ↔
      ∀ a : Fin p → ℝ, |a ⬝ᵥ d| ≤ √c * √(a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ a)) := by
  have h0 : 0 ≤ d ⬝ᵥ ((Xᵀ * X) *ᵥ d) := by
    rw [nlm_design_quad]
    exact sum_nonneg fun i _ => mul_self_nonneg _
  constructor
  · intro h a
    have h1 : a ⬝ᵥ d = ((olsG X)ᵀ *ᵥ a) ⬝ᵥ (X *ᵥ d) := by
      rw [dotProduct_mulVec, mulVec_transpose, vecMul_vecMul, ols_g_mul_x hu, vecMul_one]
    have h2 : (a ⬝ᵥ d) ^ 2 ≤ (a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ a)) * (d ⬝ᵥ ((Xᵀ * X) *ᵥ d)) := by
      rw [h1, nlm_design_quad, ← ols_c_dot hu]
      have h3 := sum_mul_sq_le_sq_mul_sq univ ((olsG X)ᵀ *ᵥ a) (X *ᵥ d)
      simpa only [dotProduct, sq] using h3
    rw [← Real.sqrt_mul hc]
    refine Real.abs_le_sqrt (h2.trans ?_)
    rw [mul_comm c]
    refine mul_le_mul_of_nonneg_left h ?_
    rw [← ols_c_dot hu]
    exact sum_nonneg fun i _ => mul_self_nonneg _
  · intro h
    have h1 := h ((Xᵀ * X) *ᵥ d)
    rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, dotProduct_comm _ d,
      abs_of_nonneg h0] at h1
    by_contra h2
    have h3 : √c < √(d ⬝ᵥ ((Xᵀ * X) *ᵥ d)) := Real.sqrt_lt_sqrt hc (not_le.1 h2)
    have h4 := Real.mul_self_sqrt h0
    nlinarith [Real.sqrt_nonneg c]

/-- In the normal linear model, with the probability `1 - α`, every `a ∈ ℝ^p` satisfies
`|aᵀβ̂ - aᵀβ| ≤ √(p F_{p, n-p, α}) s √(aᵀGa)`. The interval `{aᵀb : b ∈ E_α}` is the shadow of
the ellipsoid on the direction `a`, and it is this interval.

In Lean: `G = (XᵀX)⁻¹`, `p ≥ 1`, and the upper point is a number `f ≥ 0` with `P(F > f) = α`. -/
@[book "prop:nlm-scheffe-shadows"]
theorem nlm_scheffe_shadows (h : NlmModel P X Y β σ2) (hp : 0 < p) {f α : ℝ} (hf0 : 0 ≤ f)
    (hf : (sdistF p (n - p)).real (Set.Ioi f) = α) :
    P.real {ω | ∀ a : Fin p → ℝ, |a ⬝ᵥ olsBeta X (Y ω) - a ⬝ᵥ β| ≤
      √(p * f) * √(olsS2 X (Y ω)) * √(a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ a))} = 1 - α ∧
    ∀ (y : Fin n → ℝ) (a : Fin p → ℝ), (fun b => a ⬝ᵥ b) '' nlmEllipsoid X y f =
      Set.Icc (a ⬝ᵥ olsBeta X y - √(p * f) * √(olsS2 X y) * √(a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ a)))
        (a ⬝ᵥ olsBeta X y + √(p * f) * √(olsS2 X y) * √(a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ a))) := by
  have hu := ols_isUnit h.rank_eq
  have hs : ∀ y, 0 ≤ olsS2 X y := fun y =>
    div_nonneg (nlm_rss_nonneg X y)
      (sub_nonneg.2 (Nat.cast_le.2 h.lt.le))
  have hpf : 0 ≤ (p : ℝ) * f := mul_nonneg (Nat.cast_nonneg p) hf0
  have hc : ∀ y, √(p * olsS2 X y * f) = √(p * f) * √(olsS2 X y) := fun y => by
    rw [← Real.sqrt_mul hpf]
    congr 1
    ring
  have hc0 : ∀ y, 0 ≤ (p : ℝ) * olsS2 X y * f := fun y =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg p) (hs y)) hf0
  have hmem : ∀ y b, b ∈ nlmEllipsoid X y f ↔ ∀ a : Fin p → ℝ, |a ⬝ᵥ olsBeta X y - a ⬝ᵥ b| ≤
      √(p * f) * √(olsS2 X y) * √(a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ a)) := fun y b => by
    have h1 := nlm_shadow_iff hu (hc0 y) (olsBeta X y - b)
    simp only [dotProduct_sub, hc] at h1
    rw [← h1, nlmEllipsoid, Set.mem_ofPred_eq]
  refine ⟨?_, fun y a => ?_⟩
  · rw [← (nlm_ellipsoid_coverage (C := (1 : Matrix (Fin p) (Fin p) ℝ)) h).1 f hp hf]
    congr 1
    ext ω
    exact (hmem (Y ω) β).symm
  · have hq0 : 0 ≤ a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ a) := by
      rw [← ols_c_dot hu]
      exact sum_nonneg fun i _ => mul_self_nonneg _
    ext t
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨b, hb, rfl⟩
      have h1 := abs_le.1 ((hmem y b).1 hb a)
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      obtain ⟨δ, hδ⟩ : ∃ δ, δ = t - a ⬝ᵥ olsBeta X y := ⟨_, rfl⟩
      have h3 : |δ| ≤ √(p * olsS2 X y * f * (a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ a))) := by
        rw [Real.sqrt_mul (hc0 y), hc, abs_le]
        constructor <;> linarith
      have h4 := mul_self_le_mul_self (abs_nonneg δ) h3
      rw [Real.mul_self_sqrt (mul_nonneg (hc0 y) hq0), abs_mul_abs_self] at h4
      rcases hq0.eq_or_lt with h5 | h5
      · rw [← h5, mul_zero] at h4
        have h6 : δ = 0 := mul_self_eq_zero.1 (le_antisymm h4 (mul_self_nonneg δ))
        refine ⟨olsBeta X y, ?_, by linarith⟩
        rw [nlmEllipsoid, Set.mem_ofPred_eq, sub_self, zero_dotProduct]
        exact hc0 y
      · obtain ⟨Q, hQ⟩ : ∃ Q, Q = a ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ a) := ⟨_, rfl⟩
        rw [← hQ] at h4 h5
        refine ⟨olsBeta X y + (δ / Q) • ((Xᵀ * X)⁻¹ *ᵥ a), ?_, ?_⟩
        · have e : olsBeta X y - (olsBeta X y + (δ / Q) • ((Xᵀ * X)⁻¹ *ᵥ a)) =
              (-(δ / Q)) • ((Xᵀ * X)⁻¹ *ᵥ a) := by rw [sub_add_cancel_left, neg_smul]
          rw [nlmEllipsoid, Set.mem_ofPred_eq, e, mulVec_smul, smul_dotProduct, dotProduct_smul,
            mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, dotProduct_comm _ a, ← hQ,
            smul_eq_mul, smul_eq_mul]
          have e2 : -(δ / Q) * (-(δ / Q) * Q) = δ * δ / Q := by field_simp
          rw [e2, div_le_iff₀ h5]
          exact h4
        · rw [dotProduct_add, dotProduct_smul, ← hQ, smul_eq_mul, div_mul_cancel₀ _ h5.ne', hδ]
          ring

/-- In the normal model `Y_i = β_0 + β_1 x_i + ε_i`, with `q(x) = 1/n + (x - x̄)²/S_xx`, the
probability that `β_0 + β_1 x ∈ β̂_0 + β̂_1 x ± √(2 F_{2, n-2, α}) s √q(x)` for every `x ∈ ℝ` is
at least `1 - α`.

In Lean: `S_xx > 0`, and the upper point is a number `f ≥ 0` with `P(F > f) = α`. -/
@[book "prop:nlm-working-hotelling"]
theorem nlm_working_hotelling {x : Fin n → ℝ} {β : Fin 2 → ℝ}
    (h : NlmModel P (olsSimpleDesign x) Y β σ2) (hS : 0 < ∑ i, (x i - descMean x) ^ 2)
    {f α : ℝ} (hf0 : 0 ≤ f) (hf : (sdistF 2 (n - 2)).real (Set.Ioi f) = α) :
    1 - α ≤ P.real {ω | ∀ x₀ : ℝ, |(olsBeta (olsSimpleDesign x) (Y ω) 0 +
      olsBeta (olsSimpleDesign x) (Y ω) 1 * x₀) - (β 0 + β 1 * x₀)| ≤
        √(2 * f) * √(olsS2 (olsSimpleDesign x) (Y ω)) *
          √(1 / (n : ℝ) + (x₀ - descMean x) ^ 2 / ∑ i, (x i - descMean x) ^ 2)} := by
  obtain ⟨Z, hZ, -⟩ := sdist_mvn_iso h.pos h.normal
  have := hZ.prob
  rw [← (nlm_scheffe_shadows h two_pos hf0 hf).1]
  refine measureReal_mono (fun ω hω x₀ => ?_) (measure_ne_top _ _)
  have h1 := hω ![1, x₀]
  have e1 : ∀ v : Fin 2 → ℝ, ![1, x₀] ⬝ᵥ v = v 0 + v 1 * x₀ := fun v => by
    simp [dotProduct, Fin.sum_univ_two, mul_comm]
  have e2 : ![1, x₀] ⬝ᵥ (((olsSimpleDesign x)ᵀ * olsSimpleDesign x)⁻¹ *ᵥ ![1, x₀]) =
      1 / (n : ℝ) + (x₀ - descMean x) ^ 2 / ∑ i, (x i - descMean x) ^ 2 := by
    rw [(ols_simple_formulas x hS).1]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    ring
  rw [e1, e1, e2, Nat.cast_ofNat] at h1
  exact h1

/-! ### Maximum likelihood -/

/-- The likelihood of the normal linear model for the data `y`, at `θ = (b, v)`. -/
def nlmLik (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (θ : (Fin p → ℝ) × {v : ℝ≥0 // v ≠ 0}) : ℝ :=
  mleNormLik y (X *ᵥ θ.1) θ.2

theorem nlm_sum_sq (y : Fin n → ℝ) (b : Fin p → ℝ) :
    ∑ i, (y i - (X *ᵥ b) i) ^ 2 = olsS X y b := by
  simp only [olsS, dotProduct, Pi.sub_apply, sq]

theorem nlm_rss_le (hu : IsUnit (Xᵀ * X).det) (y : Fin n → ℝ) (b : Fin p → ℝ) :
    olsRss X y ≤ olsS X y b := by
  have e0 : olsS X y (olsBeta X y) = olsRss X y := rfl
  have h1 : 0 ≤ (X *ᵥ (b - olsBeta X y)) ⬝ᵥ (X *ᵥ (b - olsBeta X y)) :=
    sum_nonneg fun i _ => mul_self_nonneg _
  rw [ols_s_split hu y b, e0]
  linarith

/-- In the normal linear model, assume `RSS > 0`. The maximum likelihood estimators are
`β̂ = (XᵀX)⁻¹Xᵀy` and `σ̂² = RSS/n`, and the maximum of the log likelihood is
`-(n/2)(ln(2π σ̂²) + 1)`. -/
@[book "prop:nlm-mle"]
theorem nlm_mle (hX : X.rank = p) (hpn : p < n) {y : Fin n → ℝ} (hr : 0 < olsRss X y) :
    ∃ hv : (olsRss X y / n).toNNReal ≠ 0,
      IsMleEstimate (nlmLik X y) (olsBeta X y, ⟨(olsRss X y / n).toNNReal, hv⟩) ∧
      Real.log (nlmLik X y (olsBeta X y, ⟨(olsRss X y / n).toNNReal, hv⟩)) =
        -((n : ℝ) / 2) * (Real.log (2 * Real.pi * (olsRss X y / n)) + 1) := by
  have hn : 0 < n := by omega
  have hu := ols_isUnit hX
  have hv : (olsRss X y / n).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 (div_pos hr (Nat.cast_pos.2 hn))).ne'
  have h1 : nlmLik X y (olsBeta X y, ⟨(olsRss X y / n).toNNReal, hv⟩) =
      mleNormMax n (olsRss X y) := mle_norm_lik_eq_max hn hr (nlm_sum_sq y _)
  refine ⟨hv, fun θ => ?_, ?_⟩
  · rw [h1]
    exact mle_norm_lik_le hn hr (by rw [nlm_sum_sq]; exact nlm_rss_le hu y _) θ.2.2
  · rw [h1, mleNormMax, Real.log_exp]

/-- In the normal linear model, the likelihood ratio `Λ` of `H₀ : Cβ = 0` satisfies
`Λ = (RSS/RSS₀)^{n/2}` and `F = ((n - p)/q)(Λ^{-2/n} - 1)`. So `F` is a decreasing function of
`Λ`, and the `F` test of the level `α` is the likelihood ratio test of the level `α`.

In Lean: for data with `RSS > 0`. The last sentence says that, for two such data `y` and `y'`,
`Λ(y) < Λ(y')` if and only if `F(y) > F(y')`, so both tests reject the same sets of data. -/
@[book "prop:nlm-f-lrt"]
theorem nlm_f_lrt (hX : X.rank = p) (hpn : p < n) (hC : NlmLinearHyp C) :
    (∀ y, 0 < olsRss X y →
      hytLrStat (nlmLik X y) {θ | NlmH0 C θ.1} =
        (olsRss X y / nlmRss0 X C y) ^ ((n : ℝ) / 2) ∧
      nlmF X C y = ((n : ℝ) - p) / q *
        (hytLrStat (nlmLik X y) {θ | NlmH0 C θ.1} ^ (-2 / (n : ℝ)) - 1)) ∧
    ∀ y y', 0 < olsRss X y → 0 < olsRss X y' →
      (hytLrStat (nlmLik X y) {θ | NlmH0 C θ.1} < hytLrStat (nlmLik X y') {θ | NlmH0 C θ.1} ↔
        nlmF X C y' < nlmF X C y) := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 (by have := hC.2.1; omega)
  have hnp : (0 : ℝ) < (n : ℝ) - p := sub_pos.2 (Nat.cast_lt.2 hpn)
  have hu := ols_isUnit hX
  have h0 : ∀ y, 0 < olsRss X y → 0 < nlmRss0 X C y := fun y hr => by
    obtain ⟨-, b₀, -, h1⟩ := nlm_rss0_eq hu hC.1 y
    rw [← h1]
    exact hr.trans_le (nlm_rss_le hu y b₀)
  have hL : ∀ y, 0 < olsRss X y → hytLrStat (nlmLik X y) {θ | NlmH0 C θ.1} =
      (olsRss X y / nlmRss0 X C y) ^ ((n : ℝ) / 2) := fun y hr => by
    obtain ⟨h1, b₀, hb, h2⟩ := nlm_rss0_eq hu hC.1 y
    have hle : ∀ b : Fin p → ℝ, C *ᵥ b = 0 → nlmRss0 X C y ≤ olsS X y b := fun b hb =>
      ciInf_le (f := fun b : {b : Fin p → ℝ // C *ᵥ b = 0} => olsS X y b)
        ⟨olsRss X y, Set.forall_mem_range.2 fun b => nlm_rss_le hu y b⟩ ⟨b, hb⟩
    have hv : ∀ s : ℝ, 0 < s → (s / n).toNNReal ≠ 0 := fun s hs =>
      (Real.toNNReal_pos.2 (div_pos hs hn')).ne'
    have e1 : ⨆ θ, nlmLik X y θ = mleNormMax n (olsRss X y) :=
      mle_norm_sup hn hr (fun θ : (Fin p → ℝ) × {v : ℝ≥0 // v ≠ 0} => X *ᵥ θ.1)
        (fun θ => θ.2) (fun θ => θ.2.2)
        (fun θ => by rw [nlm_sum_sq]; exact nlm_rss_le hu y _)
        (θ₀ := (olsBeta X y, ⟨_, hv _ hr⟩)) (nlm_sum_sq y _) rfl
    have e2 : ⨆ θ : {θ : (Fin p → ℝ) × {v : ℝ≥0 // v ≠ 0} | NlmH0 C θ.1}, nlmLik X y θ =
        mleNormMax n (nlmRss0 X C y) :=
      mle_norm_sup hn (h0 y hr)
        (fun θ : {θ : (Fin p → ℝ) × {v : ℝ≥0 // v ≠ 0} | NlmH0 C θ.1} => X *ᵥ θ.1.1)
        (fun θ => θ.1.2) (fun θ => θ.1.2.2)
        (fun θ => by rw [nlm_sum_sq]; exact hle _ θ.2)
        (θ₀ := ⟨(b₀, ⟨_, hv _ (h0 y hr)⟩), hb⟩) ((nlm_sum_sq y _).trans h2) rfl
    rw [hytLrStat, e1, e2, mle_norm_ratio hn hr (h0 y hr)]
  have hF : ∀ y, 0 < olsRss X y →
      nlmF X C y = ((n : ℝ) - p) / q * ((olsRss X y / nlmRss0 X C y)⁻¹ - 1) := fun y hr => by
    have h1 := (h0 y hr).ne'
    rw [nlmF]
    field_simp
  refine ⟨fun y hr => ⟨hL y hr, ?_⟩, fun y y' hr hr' => ?_⟩
  · have h1 := div_pos hr (h0 y hr)
    have e : (n : ℝ) / 2 * (-2 / n) = -1 := by field_simp
    rw [hL y hr, ← Real.rpow_mul h1.le, e, Real.rpow_neg_one, hF y hr]
  · have h1 := div_pos hr (h0 y hr)
    have h2 := div_pos hr' (h0 y' hr')
    rw [hL y hr, hL y' hr', hF y hr, hF y' hr', Real.rpow_lt_rpow_iff h1.le h2.le (by positivity),
      mul_lt_mul_iff_right₀ (div_pos hnp hq'), sub_lt_sub_iff_right, inv_lt_inv₀ h2 h1]

end FTest

/-! ### Aitken's theorem -/

section Aitken

variable {V : Matrix (Fin n) (Fin n) ℝ}

/-- For a positive definite matrix `V` there is an invertible matrix `K` with `K V Kᵀ = I`, and
then `V⁻¹ = KᵀK`. -/
theorem nlm_whiten (hV : V.PosDef) : ∃ K : Matrix (Fin n) (Fin n) ℝ,
    K * V * Kᵀ = 1 ∧ V⁻¹ = Kᵀ * K ∧ Kᵀ * (K * V) = 1 ∧ IsUnit K.det := by
  have hs : Vᵀ = V := by
    have h := hV.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨U, d, hU, hVd, -, -⟩ := sdist_spectral hs
  have hd : ∀ i, 0 < d i := fun i => by
    have hx1 : Uᵀ *ᵥ (U *ᵥ Pi.single i (1 : ℝ)) = Pi.single i 1 := by
      rw [mulVec_mulVec, hU, one_mulVec]
    have hx0 : U *ᵥ Pi.single i (1 : ℝ) ≠ 0 := fun h0 => by
      rw [h0, mulVec_zero] at hx1
      have h2 := congrFun hx1 i
      rw [Pi.single_eq_same] at h2
      exact zero_ne_one h2
    have h1 := hV.dotProduct_mulVec_pos hx0
    have e : (Pi.single i (d i * 1) : Fin n → ℝ) = d i • Pi.single i (1 : ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul]
    have h2 : V *ᵥ (U *ᵥ Pi.single i (1 : ℝ)) = d i • (U *ᵥ Pi.single i (1 : ℝ)) := by
      rw [hVd, ← mulVec_mulVec, hx1, ← mulVec_mulVec, diagonal_mulVec_single, e, mulVec_smul]
    rw [h2, dotProduct_smul, smul_eq_mul, star_trivial] at h1
    have h3 : 0 ≤ (U *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (U *ᵥ Pi.single i (1 : ℝ)) :=
      sum_nonneg fun j _ => mul_self_nonneg _
    by_contra h4
    have h5 := mul_nonneg (neg_nonneg.2 (not_lt.1 h4)) h3
    linarith
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin n) (Fin n) ℝ, D = diagonal fun i => (√(d i))⁻¹ := ⟨_, rfl⟩
  have hDT : Dᵀ = D := by rw [hD, diagonal_transpose]
  have hDD : D * diagonal d * D = 1 := by
    rw [hD, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun i => ?_)
    rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt (hd i).le, inv_mul_cancel₀ (hd i).ne']
  have h1 : D * Uᵀ * V * (D * Uᵀ)ᵀ = 1 := by
    rw [transpose_mul, transpose_transpose, hDT, hVd]
    calc D * Uᵀ * (U * diagonal d * Uᵀ) * (U * D)
        = D * (Uᵀ * U) * diagonal d * (Uᵀ * U) * D := by simp only [Matrix.mul_assoc]
      _ = D * diagonal d * D := by rw [hU, Matrix.mul_one, Matrix.mul_one]
      _ = 1 := hDD
  obtain ⟨K, hK⟩ : ∃ K, K = D * Uᵀ := ⟨_, rfl⟩
  rw [← hK] at h1
  have h2 : Kᵀ * (K * V) = 1 := mul_eq_one_comm.1 h1
  have h3 : V * (Kᵀ * K) = 1 := by
    rw [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc] at h1
    exact mul_eq_one_comm.1 h1
  refine ⟨K, h1, inv_eq_right_inv h3, h2, ?_⟩
  rw [Matrix.mul_assoc] at h1
  exact IsUnit.of_mul_eq_one _ (by rw [← det_mul, h1, det_one])

/-- The number `s_V² = (y - Xβ̂_GLS)ᵀ V⁻¹ (y - Xβ̂_GLS) / (n - p)`. -/
def nlmGlsS2 (X : Matrix (Fin n) (Fin p) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : ℝ :=
  nlmGlsS X V y (nlmGls X V y) / ((n : ℝ) - p)

/-- The vector `c = V⁻¹ X (XᵀV⁻¹X)⁻¹ a`, with `cᵀY = aᵀβ̂_GLS`. -/
def nlmGlsC (X : Matrix (Fin n) (Fin p) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (a : Fin p → ℝ) :
    Fin n → ℝ :=
  V⁻¹ *ᵥ (X *ᵥ ((Xᵀ * V⁻¹ * X)⁻¹ *ᵥ a))

/-- The linear model `Y = Xβ + ε` with `rank X = p`, `p < n`, `E ε = 0` and `Cov ε = σ² V`, for a
known positive definite matrix `V`. -/
structure NlmGlsModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Matrix (Fin n) (Fin p) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (Y : Ω → Fin n → ℝ)
    (β : Fin p → ℝ) (σ2 : ℝ) : Prop where
  rank_eq : X.rank = p
  lt : p < n
  pos : 0 < σ2
  posDef : V.PosDef
  memLp : ∀ i, MemLp (fun ω => olsErr X β (Y ω) i) 2 P
  mean_zero : ∀ i, ∫ ω, olsErr X β (Y ω) i ∂P = 0
  cov : ∀ i j, ∫ ω, olsErr X β (Y ω) i * olsErr X β (Y ω) j ∂P = σ2 * V i j

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Fin n → ℝ} {β : Fin p → ℝ}
  {σ2 : ℝ} {K : Matrix (Fin n) (Fin n) ℝ}

theorem nlm_err_k (y : Fin n → ℝ) : olsErr (K * X) β (K *ᵥ y) = K *ᵥ olsErr X β y := by
  rw [olsErr, olsErr, mulVec_sub, mulVec_mulVec]

/-- The model for `K Y`, `K X` and `K ε` is the ordinary linear model. -/
theorem NlmGlsModel.whiten [IsFiniteMeasure P] (h : NlmGlsModel P X V Y β σ2)
    (h1 : K * V * Kᵀ = 1) (hK : IsUnit K.det) :
    OlsLinearModel P (K * X) (fun ω => K *ᵥ Y ω) β σ2 := by
  have hI : ∀ i j a b, Integrable (fun ω => K i a * K j b *
      (olsErr X β (Y ω) a * olsErr X β (Y ω) b)) P := fun i j a b =>
    ((h.memLp a).integrable_mul (h.memLp b)).const_mul _
  refine ⟨by rw [rank_mul_eq_right_of_isUnit_det _ _ hK, h.rank_eq], h.lt, h.pos, fun i => ?_,
    fun i => ?_, fun i j => ?_⟩
  · simp only [nlm_err_k, mulVec, dotProduct]
    exact memLp_finsetSum _ fun a _ => (h.memLp a).const_mul _
  · simp only [nlm_err_k, mulVec, dotProduct]
    rw [integral_finsetSum _ fun a _ => ((h.memLp a).integrable one_le_two).const_mul _]
    simp only [integral_const_mul, h.mean_zero, mul_zero, sum_const_zero]
  · have e : ∀ ω, olsErr (K * X) β (K *ᵥ Y ω) i * olsErr (K * X) β (K *ᵥ Y ω) j =
        ∑ a, ∑ b, K i a * K j b * (olsErr X β (Y ω) a * olsErr X β (Y ω) b) := fun ω => by
      rw [nlm_err_k]
      exact ols_dot_err_expand (K i) (K j) _
    have e2 : ∀ a, ∫ ω, ∑ b, K i a * K j b * (olsErr X β (Y ω) a * olsErr X β (Y ω) b) ∂P =
        ∑ b, K i a * K j b * (σ2 * V a b) := fun a => by
      rw [integral_finsetSum _ fun b _ => hI i j a b]
      exact sum_congr rfl fun b _ => by rw [integral_const_mul, h.cov]
    have e3 : ∑ a, ∑ b, K i a * K j b * (σ2 * V a b) = σ2 * (K * V * Kᵀ) i j := by
      simp only [Matrix.mul_apply, transpose_apply, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI i j a b,
      sum_congr rfl fun a _ => e2 a, e3, h1, Matrix.one_apply]
    split_ifs <;> simp

theorem nlm_gls_gram (hW : V⁻¹ = Kᵀ * K) : (K * X)ᵀ * (K * X) = Xᵀ * V⁻¹ * X := by
  rw [hW, transpose_mul]
  simp only [Matrix.mul_assoc]

theorem nlm_gls_eq (hW : V⁻¹ = Kᵀ * K) (y : Fin n → ℝ) :
    olsBeta (K * X) (K *ᵥ y) = nlmGls X V y := by
  have h2 : (K * X)ᵀ *ᵥ (K *ᵥ y) = Xᵀ *ᵥ (V⁻¹ *ᵥ y) := by
    rw [hW, transpose_mul, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [olsBeta, nlmGls, nlm_gls_gram hW, h2]

theorem nlm_gls_rss (hW : V⁻¹ = Kᵀ * K) (y : Fin n → ℝ) :
    olsRss (K * X) (K *ᵥ y) = nlmGlsS X V y (nlmGls X V y) := by
  have h2 : olsResid (K * X) (K *ᵥ y) = K *ᵥ (y - X *ᵥ nlmGls X V y) := by
    rw [olsResid, olsFitted, nlm_gls_eq hW, mulVec_sub, mulVec_mulVec]
  rw [olsRss, h2, nlmGlsS]
  generalize y - X *ᵥ nlmGls X V y = u
  rw [hW, ← mulVec_mulVec, dotProduct_mulVec u Kᵀ, vecMul_transpose]

theorem nlm_glsC_eq (hW : V⁻¹ = Kᵀ * K) (a : Fin p → ℝ) :
    Kᵀ *ᵥ nlmC0 (K * X) a = nlmGlsC X V a := by
  rw [nlmC0, nlm_gls_gram hW, nlmGlsC]
  generalize (Xᵀ * V⁻¹ * X)⁻¹ *ᵥ a = z
  rw [hW, ← mulVec_mulVec, ← mulVec_mulVec]

/-- Assume `Y = Xβ + ε` with `rank X = p`, `E ε = 0` and `Cov ε = σ² V`, where `V` is known and
positive definite.

1. For every `a ∈ ℝ^p`, `aᵀβ̂_GLS` is the best linear unbiased estimator of `aᵀβ`.
2. `Cov β̂_GLS = σ² (XᵀV⁻¹X)⁻¹`.
3. The statistic `s_V² = (1/(n - p)) (Y - Xβ̂_GLS)ᵀ V⁻¹ (Y - Xβ̂_GLS)` is unbiased for `σ²`.
4. If the errors are normal, the results of the theorem on normal inference hold with `β̂_GLS`,
`s_V²` and `(XᵀV⁻¹X)⁻¹` in place of `β̂`, `s²` and `(XᵀX)⁻¹`.

In Lean: `p < n`, as in the linear model. In part 1, `aᵀβ̂_GLS = cᵀY` with the vector `c` of
`nlmGlsC`, and the variance of an unbiased `cᵀY` is `E (cᵀY - aᵀβ)²`. Part 2 also says that
`E β̂_GLS = β`. -/
@[book "thm:nlm-aitken"]
theorem nlm_aitken [IsProbabilityMeasure P] (h : NlmGlsModel P X V Y β σ2) :
    (∀ a, (∀ y, a ⬝ᵥ nlmGls X V y = nlmGlsC X V a ⬝ᵥ y) ∧
      NlmLinearUnbiased X a (nlmGlsC X V a) ∧
      ∀ c, NlmLinearUnbiased X a c →
        ∫ ω, (nlmGlsC X V a ⬝ᵥ Y ω - a ⬝ᵥ β) ^ 2 ∂P ≤ ∫ ω, (c ⬝ᵥ Y ω - a ⬝ᵥ β) ^ 2 ∂P) ∧
    (∀ j k, ∫ ω, nlmGls X V (Y ω) j ∂P = β j ∧
      ∫ ω, (nlmGls X V (Y ω) j - β j) * (nlmGls X V (Y ω) k - β k) ∂P =
        σ2 * (Xᵀ * V⁻¹ * X)⁻¹ j k) ∧
    ∫ ω, nlmGlsS2 X V (Y ω) ∂P = σ2 ∧
    (SdistIsMvn P (fun ω => olsErr X β (Y ω)) 0 (σ2 • V) →
      SdistIsMvn P (fun ω => nlmGls X V (Y ω)) β (σ2 • (Xᵀ * V⁻¹ * X)⁻¹) ∧
      P.map (fun ω => ((n : ℝ) - p) * nlmGlsS2 X V (Y ω) / σ2) = sdistChiSq (n - p) ∧
      IndepFun (fun ω => nlmGls X V (Y ω)) (fun ω => nlmGlsS2 X V (Y ω)) P ∧
      ∀ j, P.map (fun ω => (nlmGls X V (Y ω) j - β j) /
        (√(nlmGlsS2 X V (Y ω)) * √((Xᵀ * V⁻¹ * X)⁻¹ j j))) = sdistT (n - p)) := by
  obtain ⟨K, h1, hW, h3, hK⟩ := nlm_whiten h.posDef
  have hM := h.whiten h1 hK
  have hb : ∀ y, olsBeta (K * X) (K *ᵥ y) = nlmGls X V y := nlm_gls_eq hW
  have hg : (K * X)ᵀ * (K * X) = Xᵀ * V⁻¹ * X := nlm_gls_gram hW
  have hs : ∀ y, olsS2 (K * X) (K *ᵥ y) = nlmGlsS2 X V y := fun y => by
    rw [olsS2, nlm_gls_rss hW, nlmGlsS2]
  have hd : ∀ c y, c ⬝ᵥ (K *ᵥ y) = (Kᵀ *ᵥ c) ⬝ᵥ y := fun c y => by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have hub : ∀ a c, NlmLinearUnbiased X a (Kᵀ *ᵥ c) ↔ NlmLinearUnbiased (K * X) a c :=
    fun a c => by simp only [NlmLinearUnbiased, ← hd, mulVec_mulVec]
  refine ⟨fun a => ?_, fun j k => ?_, ?_, fun hN => ?_⟩
  · obtain ⟨g1, g2, -⟩ := (nlm_gauss_markov hM).1 a
    rw [← nlm_glsC_eq hW a]
    refine ⟨fun y => by rw [← hd, ← g1, hb], (hub a _).2 g2.1, fun c hc => ?_⟩
    have hc' : Kᵀ *ᵥ ((K * V) *ᵥ c) = c := by rw [mulVec_mulVec, h3, one_mulVec]
    have hc2 : NlmLinearUnbiased (K * X) a ((K * V) *ᵥ c) := (hub a _).1 (by rwa [hc'])
    have e1 : ∫ ω, (nlmC0 (K * X) a ⬝ᵥ (K *ᵥ Y ω) - a ⬝ᵥ β) ^ 2 ∂P = _ := nlm_var_linear hM g2.1
    have e2 : ∫ ω, (((K * V) *ᵥ c) ⬝ᵥ (K *ᵥ Y ω) - a ⬝ᵥ β) ^ 2 ∂P = _ := nlm_var_linear hM hc2
    simp only [hd, hc'] at e1 e2
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (g2.2 _ hc2) h.pos.le
  · have g := ols_moments hM j k
    simp only [hb, hg] at g
    exact g
  · have g := (ols_rss_expectation hM).2
    simp only [hs] at g
    exact g
  · have hN' : OlsNormalErrors P (K * X) (fun ω => K *ᵥ Y ω) β σ2 := by
      have g := sdist_mvn_affine hN K 0
      have e1 : K * (σ2 • V) * Kᵀ = σ2 • 1 := by rw [Matrix.mul_smul, Matrix.smul_mul, h1]
      simp only [e1, mulVec_zero, add_zero] at g
      simp only [OlsNormalErrors, nlm_err_k]
      exact g
    obtain ⟨g1, ⟨g2, g3⟩, g4, g5⟩ := ols_normal_inference hM hN'
    simp only [← g2] at g3
    simp only [hs, hb, hg] at g1 g3 g4 g5
    exact ⟨g1, g3, g4, g5⟩

end Aitken

/-! ### The sandwich estimator -/

section Sandwich

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Fin n → ℝ} {β : Fin p → ℝ}

/-- The sandwich estimator `V̂ = G (∑ e_i² x_i x_iᵀ) G`, with `G = (XᵀX)⁻¹`. -/
def nlmSandwich (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (Xᵀ * X)⁻¹ * (∑ i, olsResid X y i ^ 2 • vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹

/-- Let the errors be independent with mean 0 and the variances `σ_i²`, and let `e = (I - H)Y` be
the residuals.

1. `E e_i² = (1 - h_ii)² σ_i² + ∑_{j ≠ i} h_ij² σ_j²`. If all `σ_j² = σ²`, this is
`(1 - h_ii) σ²`.
2. The **sandwich estimator** `V̂ = G (∑ e_i² x_i x_iᵀ) G` satisfies
`E V̂ = G (∑ E(e_i²) x_i x_iᵀ) G`.

In Lean: `G = (XᵀX)⁻¹`, the variance `σ_i²` is `s i`, and the mean of a random matrix is taken
entry by entry. -/
@[book "prop:nlm-sandwich"]
theorem nlm_sandwich (hX : X.rank = p) (hi : iIndepFun (fun i ω => olsErr X β (Y ω) i) P)
    (h2 : ∀ i, MemLp (fun ω => olsErr X β (Y ω) i) 2 P)
    (h0 : ∀ i, ∫ ω, olsErr X β (Y ω) i ∂P = 0) {s : Fin n → ℝ}
    (hs : ∀ i, ∫ ω, olsErr X β (Y ω) i ^ 2 ∂P = s i) :
    (∀ i, ∫ ω, olsResid X (Y ω) i ^ 2 ∂P =
      (1 - olsHat X i i) ^ 2 * s i + ∑ j ∈ univ.erase i, olsHat X i j ^ 2 * s j) ∧
    (∀ v, (∀ j, s j = v) → ∀ i, ∫ ω, olsResid X (Y ω) i ^ 2 ∂P = (1 - olsHat X i i) * v) ∧
    ∀ j k, ∫ ω, nlmSandwich X (Y ω) j k ∂P =
      ((Xᵀ * X)⁻¹ * (∑ i, (∫ ω, olsResid X (Y ω) i ^ 2 ∂P) • vecMulVec (X i) (X i)) *
        (Xᵀ * X)⁻¹) j k := by
  have hu := ols_isUnit hX
  have hc : ∀ a b, ∫ ω, olsErr X β (Y ω) a * olsErr X β (Y ω) b ∂P =
      if a = b then s a else 0 := fun a b => by
    split_ifs with hab
    · subst hab
      rw [← hs a]
      exact integral_congr_ae (.of_forall fun ω => (sq _).symm)
    · exact ((hi.indepFun hab).integral_fun_mul_eq_mul_integral (h2 a).aestronglyMeasurable
        (h2 b).aestronglyMeasurable).trans (by rw [h0 a, zero_mul])
  obtain ⟨M, hM⟩ : ∃ M, M = 1 - olsHat X := ⟨_, rfl⟩
  have he : ∀ ω i, olsResid X (Y ω) i = M i ⬝ᵥ olsErr X β (Y ω) := fun ω i => by
    rw [hM]
    exact congrFun (ols_resid_err hu _ β) i
  have hE : ∀ i, Integrable (fun ω => olsResid X (Y ω) i ^ 2) P ∧
      ∫ ω, olsResid X (Y ω) i ^ 2 ∂P = ∑ a, M i a ^ 2 * s a := fun i => by
    have e : ∀ ω, olsResid X (Y ω) i ^ 2 =
        ∑ a, ∑ b, M i a * M i b * (olsErr X β (Y ω) a * olsErr X β (Y ω) b) := fun ω => by
      rw [he, sq, ols_dot_err_expand]
    have hI : ∀ a b, Integrable (fun ω => M i a * M i b *
        (olsErr X β (Y ω) a * olsErr X β (Y ω) b)) P := fun a b =>
      ((h2 a).integrable_mul (h2 b)).const_mul _
    simp only [e]
    refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI a b, ?_⟩
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI a b]
    refine sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hI a b]
    simp only [integral_const_mul, hc]
    rw [sum_eq_single a (fun b _ hb => by simp [hb.symm]) (by simp)]
    simp [sq]
  refine ⟨fun i => ?_, fun v hv i => ?_, fun j k => ?_⟩
  · rw [(hE i).2, ← add_sum_erase _ _ (mem_univ i)]
    congr 1
    · rw [hM, Matrix.sub_apply, one_apply_eq]
    · refine sum_congr rfl fun j hj => ?_
      rw [hM, Matrix.sub_apply, one_apply_ne (ne_of_mem_erase hj).symm, zero_sub, neg_sq]
  · rw [(hE i).2]
    simp only [hv]
    rw [← sum_mul]
    congr 1
    have h5 := congrFun (congrFun (ols_proj_mul_self hu) i) i
    rw [Matrix.mul_apply, Matrix.sub_apply, one_apply_eq] at h5
    rw [← h5, hM]
    refine sum_congr rfl fun a _ => ?_
    have h6 : (1 - olsHat X) a i = (1 - olsHat X) i a :=
      congrFun (congrFun (ols_proj_transpose (X := X)) i) a
    rw [h6, sq]
  · have e6 : ∀ w : Fin n → ℝ, ((Xᵀ * X)⁻¹ * (∑ i, w i • vecMulVec (X i) (X i)) *
        (Xᵀ * X)⁻¹) j k =
          ∑ i, w i * ((Xᵀ * X)⁻¹ * vecMulVec (X i) (X i) * (Xᵀ * X)⁻¹) j k := fun w => by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Eq.trans ?_ (e6 fun i => ∫ ω, olsResid X (Y ω) i ^ 2 ∂P).symm
    have e7 : ∀ ω, nlmSandwich X (Y ω) j k = ∑ i, olsResid X (Y ω) i ^ 2 *
        ((Xᵀ * X)⁻¹ * vecMulVec (X i) (X i) * (Xᵀ * X)⁻¹) j k := fun ω =>
      e6 fun i => olsResid X (Y ω) i ^ 2
    simp only [e7]
    rw [integral_finsetSum _ fun i _ => (hE i).1.mul_const _]
    exact sum_congr rfl fun i _ => integral_mul_const _ _

end Sandwich

/-! ### The overall `F` test and the one-way layout -/

section AnovaF

/-- If the first column of `X` is `1`, the test of `β_2 = ⋯ = β_p = 0` has `RSS₀ = TSS` and
`F = ((TSS - RSS)/(p - 1))/(RSS/(n - p)) = (R²/(p - 1))/((1 - R²)/(n - p)) ∼ F(p - 1, n - p)`
under `H₀`.

In Lean: part 1 of the corollary, part 2 is `nlm_one_way_f`. The matrix `X` has the columns
`0, ..., q`, so `p = q + 1`, and `C` is the matrix with `Cβ = (β_1, ..., β_q)`. The form with
`R²` needs `TSS > 0`. -/
@[book "cor:nlm-anova-f"]
theorem nlm_overall_f {q : ℕ} {X : Matrix (Fin n) (Fin (q + 1)) ℝ} (hX1 : ∀ i, X i 0 = 1)
    (hq : 0 < q) {C : Matrix (Fin q) (Fin (q + 1)) ℝ}
    (hC : C = Matrix.of fun i => Pi.single i.succ 1) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → Fin n → ℝ} {β : Fin (q + 1) → ℝ} {σ2 : ℝ}
    (h : NlmModel P X Y β σ2) :
    (NlmH0 C β ↔ ∀ i : Fin q, β i.succ = 0) ∧
    (∀ y, nlmRss0 X C y = olsTss y ∧
      nlmF X C y = (olsTss y - olsRss X y) / q / (olsRss X y / ((n : ℝ) - (q + 1))) ∧
      (0 < olsTss y →
        nlmF X C y = olsR2 X y / q / ((1 - olsR2 X y) / ((n : ℝ) - (q + 1))))) ∧
    (NlmH0 C β → P.map (fun ω => nlmF X C (Y ω)) = sdistF q (n - (q + 1))) := by
  have hu := ols_isUnit h.rank_eq
  have hv : ∀ (b : Fin (q + 1) → ℝ) (i : Fin q), (C *ᵥ b) i = b i.succ := fun b i => by
    rw [hC]
    simp [mulVec]
  have hCC : C * Cᵀ = 1 := by
    ext i j
    have h1 : (C * Cᵀ) i j = (C *ᵥ (Cᵀ).col j) i := rfl
    rw [h1, hv, hC, Matrix.one_apply]
    simp [Matrix.col, Pi.single_apply, Function.swap]
  have hCr : C.rank = q := by
    refine le_antisymm (rank_le_height _) ?_
    have h1 := rank_mul_le_left C Cᵀ
    rwa [hCC, rank_one, Fintype.card_fin] at h1
  have hr0 : ∀ y, nlmRss0 X C y = olsTss y := fun y => by
    have hs : ∀ b, C *ᵥ b = 0 → olsS X y b = olsTss y + n * (descMean y - b 0) ^ 2 :=
      fun b hb => by
        have hXb : X *ᵥ b = fun _ => b 0 := by
          funext i
          rw [mulVec, dotProduct, Fin.sum_univ_succ, hX1, one_mul, sum_eq_zero, add_zero]
          intro j _
          rw [← hv b j, hb, Pi.zero_apply, mul_zero]
        have e : ∀ i, (y - fun _ : Fin n => b 0) i * (y - fun _ : Fin n => b 0) i =
            (y i - descMean y) ^ 2 + 2 * (descMean y - b 0) * (y i - descMean y) +
              (descMean y - b 0) ^ 2 := fun i => by
          rw [Pi.sub_apply]
          ring
        rw [olsS, hXb, olsTss, dotProduct, sum_congr rfl fun i _ => e i, sum_add_distrib,
          sum_add_distrib, ← mul_sum, desc_sum_sub_mean, mul_zero, add_zero, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    obtain ⟨b₀, hb0, hb1⟩ := (nlm_rss0_eq hu hCr y).2
    refine le_antisymm ?_ ?_
    · have hz : C *ᵥ Pi.single 0 (descMean y) = 0 := by
        funext i
        rw [hv, Pi.single_eq_of_ne (Fin.succ_ne_zero i), Pi.zero_apply]
      have hb : BddBelow (Set.range fun b : {b : Fin (q + 1) → ℝ // C *ᵥ b = 0} =>
          olsS X y b) := ⟨olsTss y, Set.forall_mem_range.2 fun b => by
        rw [hs b b.2]
        exact le_add_of_nonneg_right (by positivity)⟩
      refine (ciInf_le hb ⟨_, hz⟩).trans_eq ?_
      rw [hs _ hz, Pi.single_eq_same, sub_self]
      ring
    · rw [← hb1, hs b₀ hb0]
      exact le_add_of_nonneg_right (by positivity)
  have hF : ∀ y, nlmF X C y =
      (olsTss y - olsRss X y) / q / (olsRss X y / ((n : ℝ) - (q + 1))) := fun y => by
    rw [nlmF, hr0, Nat.cast_add, Nat.cast_one]
  refine ⟨⟨fun h0 i => ?_, fun h0 => ?_⟩, fun y => ⟨hr0 y, hF y, fun ht => ?_⟩, fun h0 => ?_⟩
  · have h1 : C *ᵥ β = 0 := h0
    rw [← hv β i, h1, Pi.zero_apply]
  · funext i
    rw [hv, h0, Pi.zero_apply]
  · have h3 := ((ols_r2_decomposition h.rank_eq ⟨0, hX1⟩ y).2 ht).1
    obtain ⟨u, hu1⟩ : ∃ u, olsRss X y = olsTss y * u :=
      ⟨olsRss X y / olsTss y, (mul_div_cancel₀ _ ht.ne').symm⟩
    have e : olsTss y - olsTss y * u = olsTss y * (1 - u) := by ring
    rw [hF, h3, sub_sub_cancel, hu1, mul_div_cancel_left₀ _ ht.ne', e, mul_div_assoc,
      mul_div_assoc (olsTss y) u, mul_div_mul_left _ _ ht.ne']
  · exact ((nlm_f_test h ⟨hCr, hq, Nat.le_succ q⟩ rfl).2.2.1 h0).2

/-- In the one-way layout, the test of equal group means uses
`F = (∑ n_i (Ȳ_i - Ȳ)²/(k - 1))/(∑ (Y_ij - Ȳ_i)²/(n - k)) ∼ F(k - 1, n - k, λ)`, with
`λ = (1/σ²) ∑ n_i (μ_i - μ̄)²`.

In Lean: part 2 of the corollary. The layout is the model of the one-way analysis of variance,
`F` is its statistic, `n = n_1 + ⋯ + n_k`, `μ̄ = (1/n) ∑ n_i μ_i` is the argument `g`, and each
group has at least one unit. -/
@[book "cor:nlm-anova-f"]
theorem nlm_one_way_f {k : ℕ} {m : Fin k → ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → (i : Fin k) → Fin (m i) → ℝ} {μ : ℝ} {α : Fin k → ℝ} {v : ℝ≥0}
    (h : AnovaOneWay P m Y μ α v) (hm : ∀ i, 0 < m i) (hk : 1 < k) (hN : k < anovaN m)
    {g lam : ℝ} (hg : g = (∑ i, (m i : ℝ) * anovaMean μ α i) / anovaN m)
    (hl : lam = (∑ i, (m i : ℝ) * (anovaMean μ α i - g) ^ 2) / v) :
    (∀ y : (i : Fin k) → Fin (m i) → ℝ, anovaF y =
      (∑ i, (m i : ℝ) * (anovaGroupMean y i - anovaGrandMean y) ^ 2) / ((k : ℝ) - 1) /
        ((∑ i, ∑ j, (y i j - anovaGroupMean y i) ^ 2) / ((anovaN m : ℝ) - k))) ∧
    P.map (fun ω => anovaF (Y ω)) = nlmNcF (k - 1) (anovaN m - k) lam.toNNReal := by
  refine ⟨fun y => rfl, ?_⟩
  obtain ⟨Z, hZ, hY⟩ := h.std
  have hN0 : 0 < anovaN m := by omega
  have h2 : (0 : ℝ) < v := NNReal.coe_pos.2 h.pos
  have hsq : √(v : ℝ) ^ 2 = v := Real.sq_sqrt h2.le
  have hs : √(v : ℝ) ≠ 0 := (Real.sqrt_pos.2 h2).ne'
  obtain ⟨w, hw⟩ : ∃ w : (i : Fin k) × Fin (m i) → ℝ,
      ∀ i j, √(v : ℝ) * w ⟨i, j⟩ = anovaMean μ α i :=
    ⟨fun t => anovaMean μ α t.1 / √(v : ℝ), fun i j => mul_div_cancel₀ _ hs⟩
  have hW : ∀ ω, anovaSsw (Y ω) = v * (Z ω ⬝ᵥ ((1 - anovaPT m) *ᵥ Z ω)) := fun ω => by
    rw [anova_ssw_err hm (hY ω), hsq]
  have hB : ∀ ω, anovaSsb (Y ω) =
      v * ((w + Z ω) ⬝ᵥ ((anovaPT m - anovaP0 m) *ᵥ (w + Z ω))) := fun ω => by
    rw [anova_ssb_err hm hN0 (g := 0) (s := √(v : ℝ)) (z := w + Z ω) (fun i j => by
      rw [hY ω i j, Pi.add_apply, mul_add, hw, zero_add, anovaMean]), hsq]
  have hlam : w ⬝ᵥ ((anovaPT m - anovaP0 m) *ᵥ w) = lam := by
    have h5 := anova_ssb_err hm hN0 (y := fun i _ => anovaMean μ α i) (g := 0) (z := w)
      (s := √(v : ℝ)) (fun i j => by rw [hw, zero_add])
    rw [anovaSsb, anova_grand_eq hm, hsq] at h5
    simp only [anova_group_const hm (anovaMean μ α)] at h5
    rw [← hg] at h5
    rw [hl, h5, mul_div_cancel_left₀ _ h2.ne']
  rw [← hlam, ← hZ.ncF_law anovaB_transpose (anovaB_mul_self hm hN0) anovaW_transpose
    (anovaW_mul_self hm) (anovaB_mul_W hm) (anovaB_trace hm hN0 (by omega))
    (anovaW_trace hm hN.le) w]
  congr 1
  funext ω
  rw [anovaF, anovaMsb, anovaMsw, hB, hW, Nat.cast_sub hN.le, Nat.cast_sub hk.le, Nat.cast_one,
    mul_div_assoc, mul_div_assoc (v : ℝ) (Z ω ⬝ᵥ _), mul_div_mul_left _ _ h2.ne']

end AnovaF

/-! ### Properties of the noncentral chi-squared law -/

section NoncentralMean

theorem nlm_gauss_exp_sq (m : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    ∫ x, Real.exp (t * x ^ 2) ∂(gaussianReal m 1) =
      (√(1 - 2 * t))⁻¹ * Real.exp (t * (m * m) / (1 - 2 * t)) := by
  have h0 : 0 < 1 - 2 * t := by linarith
  have h1 : 1 - 2 * t ≠ 0 := h0.ne'
  have e : ∀ x : ℝ, gaussianPDFReal m 1 x * Real.exp (t * x ^ 2) =
      (√(2 * Real.pi))⁻¹ * Real.exp (t * (m * m) / (1 - 2 * t)) *
        Real.exp (-((1 - 2 * t) / 2) * (x - m / (1 - 2 * t)) ^ 2) := fun x => by
    rw [gaussianPDFReal, mul_assoc, mul_assoc (√(2 * Real.pi))⁻¹, ← Real.exp_add,
      ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one]
    congr 2
    field_simp
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, e]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun x => Real.exp (-((1 - 2 * t) / 2) * x ^ 2)),
    integral_gaussian, mul_right_comm]
  congr 1
  rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 (by positivity))]
  congr 1
  have := Real.pi_ne_zero
  field_simp

theorem nlm_ncOf_integral_exp {r : ℕ} (μ : Fin r → ℝ) {t : ℝ} (ht : t < 1 / 2) :
    ∫ x, Real.exp (t * x) ∂(nlmNcChiSqOf μ) =
      (√(1 - 2 * t))⁻¹ ^ r * Real.exp (t * (μ ⬝ᵥ μ) / (1 - 2 * t)) := by
  have e : ∀ y : Fin r → ℝ, Real.exp (t * ∑ i, y i ^ 2) = ∏ i, Real.exp (t * y i ^ 2) :=
    fun y => by rw [mul_sum, Real.exp_sum]
  have hm : Measurable fun y : Fin r → ℝ => ∑ i, y i ^ 2 := by fun_prop
  rw [nlmNcChiSqOf, integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [e]
  rw [integral_fintype_prod_eq_prod fun i (x : ℝ) => Real.exp (t * x ^ 2),
    prod_congr rfl fun i _ => nlm_gauss_exp_sq (μ i) ht, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, ← Real.exp_sum, dotProduct, mul_sum, sum_div]

/-- Two finite laws on the line with the same moment generating function on `t < 1/2` are
equal. -/
theorem nlm_ext_of_mgf {G G' : Measure ℝ} [IsFiniteMeasure G] [IsFiniteMeasure G']
    (hi : ∀ t : ℝ, t < 1 / 2 → Integrable (fun x => Real.exp (t * x)) G)
    (hi' : ∀ t : ℝ, t < 1 / 2 → Integrable (fun x => Real.exp (t * x)) G')
    (h : ∀ t : ℝ, t < 1 / 2 → ∫ x, Real.exp (t * x) ∂G = ∫ x, Real.exp (t * x) ∂G') : G = G' := by
  have hA : ∀ {F : Measure ℝ}, (∀ t : ℝ, t < 1 / 2 → Integrable (fun x => Real.exp (t * x)) F) →
      AnalyticOnNhd ℂ (complexMGF id F) {z : ℂ | z.re < 1 / 2} := fun {F} hF => by
    have h1 : Set.Iio (1 / 2) ⊆ interior (integrableExpSet id F) :=
      interior_maximal (fun t ht => hF t ht) isOpen_Iio
    exact analyticOnNhd_complexMGF.mono fun z hz => h1 hz
  have h1 : Set.EqOn (complexMGF id G) (complexMGF id G') {z : ℂ | z.re < 1 / 2} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hA hi) (hA hi')
      (convex_halfSpace_re_lt (1 / 2)).isPreconnected (z₀ := ((0 : ℝ) : ℂ)) (by simp) ?_
    have h2 : ∃ᶠ x : ℝ in nhdsWithin 0 {0}ᶜ, complexMGF id G x = complexMGF id G' x := by
      refine Filter.Eventually.frequently ?_
      have h3 : ∀ᶠ x : ℝ in nhds 0, x < 1 / 2 := Iio_mem_nhds (by norm_num)
      filter_upwards [nhdsWithin_le_nhds h3] with x hx
      rw [complexMGF_ofReal, complexMGF_ofReal]
      exact congrArg _ (h x hx)
    have h3 : Filter.Tendsto (fun x : ℝ => (x : ℂ)) (nhdsWithin 0 {0}ᶜ)
        (nhdsWithin ((0 : ℝ) : ℂ) {((0 : ℝ) : ℂ)}ᶜ) :=
      Complex.continuous_ofReal.continuousAt.continuousWithinAt.tendsto_nhdsWithin
        fun x hx hx0 => hx (Complex.ofReal_injective hx0)
    exact h3.frequently h2
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact h1 (show ((t : ℂ) * Complex.I).re < 1 / 2 by simp)

theorem nlm_mix_lintegral (r : ℕ) (lam : ℝ≥0) {t : ℝ} (ht : t < 1 / 2) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x))
        ∂((poissonMeasure (lam / 2)).bind fun j => sdistChiSq (r + 2 * j)) =
      ENNReal.ofReal ((√(1 - 2 * t))⁻¹ ^ r * Real.exp (t * lam / (1 - 2 * t))) := by
  have h0 : 0 < 1 - 2 * t := by linarith
  have h1 : 1 - 2 * t ≠ 0 := h0.ne'
  have hj : ∀ k, ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(sdistChiSq k) =
      ENNReal.ofReal ((√(1 - 2 * t))⁻¹ ^ k) := fun k => by
    rw [← ofReal_integral_eq_lintegral_ofReal (sdist_chiSq_integrable_exp k ht)
      (.of_forall fun x => (Real.exp_pos _).le), sdist_chiSq_integral_exp k ht]
  obtain ⟨c, hc⟩ : ∃ c, c = (√(1 - 2 * t))⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    positivity
  have hcc : c ^ 2 = (1 - 2 * t)⁻¹ := by rw [hc, inv_pow, Real.sq_sqrt h0.le]
  rw [Measure.lintegral_bind Measurable.of_discrete.aemeasurable
    (Measurable.aemeasurable (by fun_prop))]
  simp only [hj, ← hc]
  rw [poissonMeasure, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hs : HasSum (fun j : ℕ => Real.exp (-((lam / 2 : ℝ≥0) : ℝ)) * ((lam / 2 : ℝ≥0) : ℝ) ^ j /
      (j.factorial : ℝ) * c ^ (r + 2 * j)) (c ^ r * Real.exp (t * lam / (1 - 2 * t))) := by
    have h2 := (NormedSpace.expSeries_div_hasSum_exp ((lam : ℝ) / 2 * c ^ 2)).mul_left
      (Real.exp (-((lam : ℝ) / 2)) * c ^ r)
    rw [← Real.exp_eq_exp_ℝ] at h2
    convert h2 using 1
    · funext j
      rw [NNReal.coe_div, NNReal.coe_ofNat, pow_add, pow_mul, mul_pow]
      ring
    · have h3 : Real.exp (t * lam / (1 - 2 * t)) =
          Real.exp (-((lam : ℝ) / 2)) * Real.exp ((lam : ℝ) / 2 * c ^ 2) := by
        have h4 := mul_inv_cancel₀ h1
        rw [← Real.exp_add, hcc, div_eq_mul_inv _ (1 - 2 * t)]
        congr 1
        linear_combination (-(lam : ℝ) / 2) * h4
      rw [h3]
      ring
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg (by positivity) (pow_nonneg hc0 _)) hs.summable]
  exact tsum_congr fun j => (ENNReal.ofReal_mul (by positivity)).symm

/-- Let `U ∼ χ²(r, λ)`.

1. `E U = r + λ` and `Var U = 2r + 4λ`.
2. `E exp(tU) = (1 - 2t)^(-r/2) exp(λt/(1 - 2t))` for `t < 1/2`.
3. `U` has the law of a Poisson mixture: if `J ∼ Poisson(λ/2)` and, given `J = j`,
`U' ∼ χ²(r + 2j)`, then `U'` has the same law as `U`.
4. If `Y ∼ N_n(μ, I_n)` and `A` is symmetric with `A² = A` and rank `r`, then
`YᵀAY ∼ χ²(r, μᵀAμ)`.

In Lean: `r ≥ 1`. In part 3, the law of `U'` is the measure `bind` of the Poisson law and the
laws `χ²(r + 2j)`. -/
@[book "prop:nlm-noncentral-mean"]
theorem nlm_noncentral_mean {r : ℕ} (hr : 0 < r) (lam : ℝ≥0) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → Fin n → ℝ} {μ : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ} :
    (∫ x, x ∂(nlmNcChiSq r lam) = r + lam ∧ Var[id; nlmNcChiSq r lam] = 2 * r + 4 * lam) ∧
    (∀ t : ℝ, t < 1 / 2 → mgf id (nlmNcChiSq r lam) t =
      (1 - 2 * t) ^ (-(r : ℝ) / 2) * Real.exp (lam * t / (1 - 2 * t))) ∧
    (poissonMeasure (lam / 2)).bind (fun j => sdistChiSq (r + 2 * j)) = nlmNcChiSq r lam ∧
    (SdistIsMvn P Y μ 1 → Aᵀ = A → A * A = A → A.rank = r →
      P.map (fun ω => Y ω ⬝ᵥ (A *ᵥ Y ω)) = nlmNcChiSq r (μ ⬝ᵥ (A *ᵥ μ)).toNNReal) := by
  have hI : ∀ t : ℝ, t < 1 / 2 → ∫ x, Real.exp (t * x) ∂(nlmNcChiSq r lam) =
      (√(1 - 2 * t))⁻¹ ^ r * Real.exp (t * lam / (1 - 2 * t)) := fun t ht => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have h1 : (Pi.single 0 (√(lam : ℝ)) : Fin (r + 1) → ℝ) ⬝ᵥ Pi.single 0 (√(lam : ℝ)) = lam := by
      rw [single_dotProduct, Pi.single_eq_same, Real.mul_self_sqrt lam.coe_nonneg]
    rw [← nlm_nc_param h1, nlm_ncOf_integral_exp _ ht, h1]
  have hp : ∀ t : ℝ, t < 1 / 2 →
      0 < (√(1 - 2 * t))⁻¹ ^ r * Real.exp (t * lam / (1 - 2 * t)) := fun t ht => by
    have h0 : 0 < 1 - 2 * t := by linarith
    positivity
  have hi : ∀ t : ℝ, t < 1 / 2 → Integrable (fun x => Real.exp (t * x)) (nlmNcChiSq r lam) :=
    fun t ht => by
      by_contra h
      have h1 := hI t ht
      rw [integral_undef h] at h1
      exact (hp t ht).ne h1
  have hm : ∀ t : ℝ, t < 1 / 2 → mgf id (nlmNcChiSq r lam) t =
      (1 - 2 * t) ^ (-(r : ℝ) / 2) * Real.exp (lam * t / (1 - 2 * t)) := fun t ht => by
    have h0 : 0 < 1 - 2 * t := by linarith
    refine (hI t ht).trans ?_
    rw [mul_comm t, Real.sqrt_eq_rpow, ← Real.rpow_neg h0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul h0.le]
    congr 2
    ring
  refine ⟨?_, hm, ?_, fun hY hs hA hrk => ?_⟩
  · have hs : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) t := fun t => by
      simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
    have h1 := sdist_moments_of_cgf (G := nlmNcChiSq r lam) (v := 2 * r + 4 * lam)
      (f := fun t => -(r : ℝ) / 2 * Real.log (1 - 2 * t) + lam * t / (1 - 2 * t))
      (f' := fun t => -(r : ℝ) / 2 * (-2 / (1 - 2 * t)) + lam / (1 - 2 * t) ^ 2) hi
      (fun t ht => by
        have h0 : 0 < 1 - 2 * t := by linarith
        rw [cgf, hm t ht, Real.log_mul (Real.rpow_pos_of_pos h0 _).ne' (Real.exp_ne_zero _),
          Real.log_rpow h0, Real.log_exp])
      (fun t ht => by
        have h0 : 1 - 2 * t ≠ 0 := by linarith
        refine (((hs t).log h0).const_mul _).add ?_
        have h2 := ((hasDerivAt_id t).const_mul (lam : ℝ)).div (hs t) h0
        refine h2.congr_deriv ?_
        simp only [id]
        ring)
      (by
        have h0 : (1 : ℝ) - 2 * 0 ≠ 0 := by norm_num
        have h2 := ((hasDerivAt_const (0 : ℝ) (-2 : ℝ)).div (hs 0) h0).const_mul (-(r : ℝ) / 2)
        have h3 := (hasDerivAt_const (0 : ℝ) (lam : ℝ)).div ((hs 0).pow 2) (pow_ne_zero 2 h0)
        refine (h2.add h3).congr_deriv ?_
        norm_num
        ring)
    refine ⟨h1.1.trans ?_, h1.2⟩
    norm_num
  · have hl := fun t (ht : t < 1 / 2) => nlm_mix_lintegral r lam ht
    have hP : IsProbabilityMeasure
        ((poissonMeasure (lam / 2)).bind fun j => sdistChiSq (r + 2 * j)) := by
      refine ⟨?_⟩
      have h1 := hl 0 (by norm_num)
      simpa using h1
    have hn : ∀ t : ℝ, 0 ≤ᵐ[(poissonMeasure (lam / 2)).bind fun j => sdistChiSq (r + 2 * j)]
        fun x => Real.exp (t * x) := fun t => .of_forall fun x => (Real.exp_pos _).le
    have ha : ∀ t : ℝ, AEStronglyMeasurable (fun x => Real.exp (t * x))
        ((poissonMeasure (lam / 2)).bind fun j => sdistChiSq (r + 2 * j)) := fun t =>
      Continuous.aestronglyMeasurable (by fun_prop)
    refine nlm_ext_of_mgf (fun t ht => ?_) hi fun t ht => ?_
    · rw [← lintegral_ofReal_ne_top_iff_integrable (ha t) (hn t), hl t ht]
      exact ENNReal.ofReal_ne_top
    · rw [integral_eq_lintegral_of_nonneg_ae (hn t) (ha t), hl t ht,
        ENNReal.toReal_ofReal (hp t ht).le, hI t ht]
  · obtain ⟨Z, hZ, he⟩ := sdist_mvn_iso one_pos (by rwa [one_smul])
    simp only [he, Real.sqrt_one, one_smul]
    exact hZ.nc_quad hs hA (by rw [sdist_proj_trace hs hA, hrk]) μ

end NoncentralMean

end

end Math3.P2
