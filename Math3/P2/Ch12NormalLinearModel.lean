/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Math3.P2.Ch10LeastSquaresRegression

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

Not stated here: the maximum likelihood estimators, Aitken's theorem, the properties of the
noncentral chi-squared law, the theorems of Cochran and Craig, the law of an idempotent quadratic
form, the `F` test and its forms as a likelihood ratio test, a `t` test and an analysis of
variance, the coverage of the ellipsoids, the shadows of Scheffé, the band of Working and
Hotelling, the sandwich estimator, and the large sample results.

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

theorem nlm_c0_dot (hu : IsUnit (Xᵀ * X).det) (a : Fin p → ℝ) (y : Fin n → ℝ) :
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
  refine ⟨fun a => ⟨nlm_c0_dot hu a, And.intro (hub a) fun c hc => ?_, fun c hc hne => ?_⟩, ?_⟩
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

In Lean: the formula. That it minimizes `nlmGlsS` is not stated. -/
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
only through `‖μ‖²` is not stated. -/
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

end

end Math3.P2
