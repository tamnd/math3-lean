/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Probability.CondVar
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.IdentDistrib
import Math3.P2.Ch02SamplingLaws
import Math3.P2.Ch03PointEstimation

/-!
# P2 Chapter 5: interval estimation

This module states and proves results of Chapter 5 of the volume P2.

* Confidence sets, the coverage probability and the confidence coefficient.
* Pivots, and the confidence set with the exact level from a pivot.
* The Wilson score interval and the Clopper-Pearson interval for a proportion.
* Likelihood intervals and prediction intervals.
* The sample size for a chosen width, for a normal mean and for a proportion.
* Bonferroni's simultaneous intervals.
* The `t` interval, the paired and the two-sample `t` intervals, the interval for a normal variance
  and the normal prediction interval.
* The limits of the Wilson interval, and the coverage of the Clopper-Pearson interval.
* The transform that stabilizes the variance.

Not stated here: Welch's interval, the Wald interval, and the asymptotic level of the likelihood
interval.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P2

noncomputable section

open MeasureTheory ProbabilityTheory Finset

/-! ### Confidence sets -/

section Confidence

variable {Θ 𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Let `0 < α < 1`. A **confidence set** for `θ` with the level `1 - α` is a set
`C(X) ⊆ Θ`, computed from the data, such that `P_θ(θ ∈ C(X)) ≥ 1 - α` for every `θ ∈ Θ`.
When `C(X) = [L(X), U(X)]`, it is a confidence interval. The level is exact when equality holds
for every `θ`.

In Lean: `C x` is the set computed from the data `x`. -/
@[book "def:cint-confidence-set"]
def CintConfidenceSet (P : PestModel Θ 𝒳) (C : 𝒳 → Set Θ) (α : ℝ) : Prop :=
  ∀ θ, 1 - α ≤ (P θ).real {x | θ ∈ C x}

/-- The **coverage probability** of a confidence set `C` is the function
`γ(θ) = P_θ(θ ∈ C(X))`, `θ ∈ Θ`. Its infimum over `Θ` is the confidence coefficient of `C`. A
set has the level `1 - α` exactly when its confidence coefficient is at least `1 - α`. -/
@[book "def:cint-coverage"]
def cintCoverage (P : PestModel Θ 𝒳) (C : 𝒳 → Set Θ) (θ : Θ) : ℝ :=
  (P θ).real {x | θ ∈ C x}

/-- The confidence coefficient `inf_θ γ(θ)` of a confidence set. -/
@[book "def:cint-coverage"]
def cintConfCoeff (P : PestModel Θ 𝒳) (C : 𝒳 → Set Θ) : ℝ :=
  ⨅ θ, cintCoverage P C θ

/-- A set has the level `1 - α` exactly when its confidence coefficient is at least `1 - α`. -/
theorem cint_confidence_iff_coeff [Nonempty Θ] (P : PestModel Θ 𝒳) (C : 𝒳 → Set Θ) (α : ℝ) :
    CintConfidenceSet P C α ↔ 1 - α ≤ cintConfCoeff P C := by
  have hb : BddBelow (Set.range fun θ => cintCoverage P C θ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨θ, rfl⟩
    exact measureReal_nonneg
  rw [cintConfCoeff, le_ciInf_iff hb]
  rfl

/-- A **pivot** is a function `Q(X, θ)` of the data and the parameter whose law under `P_θ` is
the same for every `θ ∈ Θ`, and is known.

In Lean: `G` is the known law. -/
@[book "def:cint-pivot"]
def CintPivot (P : PestModel Θ 𝒳) (Q : 𝒳 → Θ → ℝ) (G : Measure ℝ) : Prop :=
  ∀ θ, (P θ).map (fun x => Q x θ) = G

/-- Let `Q(X, θ)` be a pivot whose distribution function `G` is continuous. Let
`α_1, α_2 ≥ 0` with `α_1 + α_2 = α`, and let `a` and `b` be numbers with `G(a) = α_1` and
`G(b) = 1 - α_2`. Then the set `C(X) = {θ ∈ Θ : a ≤ Q(X, θ) ≤ b}` is a confidence set with the
exact level `1 - α`. If `θ ↦ Q(x, θ)` is continuous and strictly monotone for each `x`, then
`C(X)` is an interval.

In Lean: the first sentence. The conditions on `G`, `a` and `b` are put as `G([a, b]) = 1 - α`,
which is what they give for a continuous `G`. The coverage is then `1 - α` for every `θ`.

Partial: That `C(X)` is an interval when `Q(x, θ)` is continuous and strictly monotone in `θ` is
left out. -/
@[book "thm:cint-pivot-interval"]
theorem cint_pivot_interval (P : PestModel Θ 𝒳) {Q : 𝒳 → Θ → ℝ} {G : Measure ℝ}
    (hQ : CintPivot P Q G) (hm : ∀ θ, Measurable fun x => Q x θ) {a b α : ℝ}
    (hab : G.real (Set.Icc a b) = 1 - α) (θ : Θ) :
    cintCoverage P (fun x => {θ | Q x θ ∈ Set.Icc a b}) θ = 1 - α := by
  rw [← hab, ← hQ θ, map_measureReal_apply (hm θ) measurableSet_Icc]
  rfl

end Confidence

/-! ### Intervals for a proportion -/

/-- The **Wilson score interval** with the level `1 - α` is the set
`{p ∈ [0, 1] : |p̂ - p| ≤ z_{α/2} √(p(1 - p)/n)}`.

In Lean: `z` is `z_{α/2}` and `ph` is `p̂`. -/
@[book "def:cint-wilson"]
def cintWilson (n : ℕ) (z ph : ℝ) : Set ℝ :=
  {p | p ∈ Set.Icc 0 1 ∧ |ph - p| ≤ z * √(p * (1 - p) / n)}

/-- The tail `P_p(X ≥ x)` of the binomial law `Bin(n, p)`. -/
def cintBinomTail (n x : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc x n, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- The distribution function `P_p(X ≤ x)` of the binomial law `Bin(n, p)`. -/
def cintBinomCdf (n x : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (x + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Let `x` be the observed count. The lower limit `p_L(x)` is `0` if `x = 0`, and otherwise
the solution `p` of `P_p(X ≥ x) = α/2`. The upper limit `p_U(x)` is `1` if `x = n`, and
otherwise the solution of `P_p(X ≤ x) = α/2`. The **Clopper-Pearson interval** is
`[p_L(x), p_U(x)]`.

In Lean: the tail `P_p(X ≥ x)` grows with `p` and `P_p(X ≤ x)` falls with `p`, both
continuously. So the lower limit is the least `p ∈ [0, 1]` with `P_p(X ≥ x) ≥ α/2`, and the
upper limit is the largest `p ∈ [0, 1]` with `P_p(X ≤ x) ≥ α/2`. -/
@[book "def:cint-clopper-pearson"]
def cintClopperPearson (n : ℕ) (α : ℝ) (x : ℕ) : Set ℝ :=
  Set.Icc (if x = 0 then 0 else sInf {p | p ∈ Set.Icc 0 1 ∧ α / 2 ≤ cintBinomTail n x p})
    (if x = n then 1 else sSup {p | p ∈ Set.Icc 0 1 ∧ α / 2 ≤ cintBinomCdf n x p})

/-! ### Likelihood intervals and prediction intervals -/

/-- Let `θ̂_n` maximize the log-likelihood `ℓ_n`. The **likelihood interval** with the level
`1 - α` is the set `{θ ∈ Θ : 2(ℓ_n(θ̂_n) - ℓ_n(θ)) ≤ χ²_{1,α}}`.

In Lean: `c` is the point `χ²_{1,α}`, and `ℓ` takes real values. -/
@[book "def:cint-likelihood-interval"]
def cintLikInterval {Θ : Type*} (ℓ : Θ → ℝ) (θh : Θ) (c : ℝ) : Set Θ :=
  {θ | 2 * (ℓ θh - ℓ θ) ≤ c}

/-- Let `X_1, ..., X_n, X_{n+1}` be i.i.d. with the law `P_θ`, where `X_{n+1}` is a future
value that we do not see. A **prediction interval** with the level `1 - α` is a random interval
`[L, U]`, computed from `X_1, ..., X_n`, with `P_θ(L ≤ X_{n+1} ≤ U) ≥ 1 - α` for every `θ`.

In Lean: `P θ` is the joint law of `X_1, ..., X_{n+1}`, and `L` and `U` act on the first `n`
values. -/
@[book "def:cint-prediction-interval"]
def CintPrediction {Θ : Type*} {n : ℕ} (P : Θ → Measure (Fin (n + 1) → ℝ))
    (L U : (Fin n → ℝ) → ℝ) (α : ℝ) : Prop :=
  ∀ θ, 1 - α ≤ (P θ).real
    {x | L (Fin.init x) ≤ x (Fin.last n) ∧ x (Fin.last n) ≤ U (Fin.init x)}

/-! ### The sample size -/

/-- 1. For a normal mean with known `σ`, the interval `X̄_n ± z_{α/2} σ/√n` has a half width
at most `E` if and only if `n ≥ (z_{α/2} σ / E)²`.
2. For a proportion, the Wald interval has a half width at most `E` for every value of `p̂` if
`n ≥ (z_{α/2} / (2E))²`.

In Lean: part 1, with `z = z_{α/2}`. -/
@[book "prop:cint-sample-size"]
theorem cint_sample_size_mean {z σ E : ℝ} (hz : 0 ≤ z) (hσ : 0 ≤ σ) (hE : 0 < E) {n : ℕ}
    (hn : 0 < n) : z * σ / √(n : ℝ) ≤ E ↔ (z * σ / E) ^ 2 ≤ n := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  rw [div_le_iff₀ hs, ← div_le_iff₀' hE,
    Real.le_sqrt (div_nonneg (mul_nonneg hz hσ) hE.le) (Nat.cast_nonneg n)]

/-- 1. For a normal mean with known `σ`, the interval `X̄_n ± z_{α/2} σ/√n` has a half width
at most `E` if and only if `n ≥ (z_{α/2} σ / E)²`.
2. For a proportion, the Wald interval has a half width at most `E` for every value of `p̂` if
`n ≥ (z_{α/2} / (2E))²`.

In Lean: part 2, with `z = z_{α/2}`. The half width of the Wald interval at `p̂ = p` is
`z √(p(1 - p)/n)`. -/
@[book "prop:cint-sample-size"]
theorem cint_sample_size_prop {z E p : ℝ} (hz : 0 ≤ z) (hE : 0 < E) (hp : p ∈ Set.Icc 0 1)
    {n : ℕ} (hn : 0 < n) (hnz : (z / (2 * E)) ^ 2 ≤ n) :
    z * √(p * (1 - p) / n) ≤ E := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp4 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hp0 : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (by linarith [hp.2])
  have hz2 : z ^ 2 ≤ n * (2 * E) ^ 2 := by
    rw [div_pow, div_le_iff₀ (pow_pos (by linarith) 2)] at hnz
    exact hnz
  have key : z ^ 2 * (p * (1 - p) / n) ≤ E ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hn']
    nlinarith [mul_le_mul_of_nonneg_left hp4 (sq_nonneg z)]
  calc z * √(p * (1 - p) / n) = √(z ^ 2 * (p * (1 - p) / n)) := by
        rw [Real.sqrt_mul' _ (div_nonneg hp0 hn'.le), Real.sqrt_sq hz]
    _ ≤ √(E ^ 2) := Real.sqrt_le_sqrt key
    _ = E := Real.sqrt_sq hE.le

/-! ### Simultaneous intervals -/

/-- If each `C_j` is a confidence set for `θ_j` with the level `1 - α/k`, then the family has
the simultaneous level `1 - α`, whatever the dependence between the sets.

In Lean: `A j` is the event `θ_j ∈ C_j`, under one probability measure. -/
@[book "prop:cint-bonferroni"]
theorem cint_bonferroni {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k : ℕ} {α : ℝ} (hα : 0 ≤ α) (A : Fin k → Set Ω) (hA : ∀ j, MeasurableSet (A j))
    (h : ∀ j, 1 - α / k ≤ μ.real (A j)) : 1 - α ≤ μ.real (⋂ j, A j) := by
  have hI : MeasurableSet (⋂ j, A j) := MeasurableSet.iInter hA
  have hj : ∀ j, μ.real (A j)ᶜ ≤ α / k := fun j => by
    rw [probReal_compl_eq_one_sub (hA j)]
    linarith [h j]
  have hsum : ∑ _j : Fin k, α / k ≤ α := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk, hα]
    · have hk' : (k : ℝ) ≠ 0 := (Nat.cast_pos.2 hk).ne'
      have e : (k : ℝ) * (α / k) = α := by field_simp
      rw [e]
  have hc : μ.real (⋂ j, A j)ᶜ ≤ α := by
    rw [Set.compl_iInter]
    exact (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum fun j _ => hj j).trans hsum)
  rw [probReal_compl_eq_one_sub hI] at hc
  linarith

section

open scoped NNReal

/-! ### Intervals for normal samples -/

section Normal

open Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Let `X_1, ..., X_n` be a sample from `N(μ, σ²)`, with `n ≥ 2` and both parameters unknown.
Then `X̄_n ± t_{n-1, α/2} S_n / √n` is a confidence interval for `μ` with the exact level
`1 - α`.

In Lean: `t` is a number with `P(T > t) = α/2` for `T ∼ t(n - 1)`. The coverage is `1 - α` for
every `μ` and every `σ > 0`. -/
@[book "thm:cint-t-interval"]
theorem cint_t_interval {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {μ : ℝ} {σ : ℝ≥0} (hσ : σ ≠ 0)
    (hX : DescIidSample P X (gaussianReal μ (σ ^ 2))) {t α : ℝ} (hα : α < 1)
    (ht : (sdistT (n - 1)).real (Set.Ioi t) = α / 2) :
    P.real {ω | μ ∈ Set.Icc ((descMean fun i => X i ω) - t * (descSampleSd fun i => X i ω) / √n)
      ((descMean fun i => X i ω) + t * (descSampleSd fun i => X i ω) / √n)} = 1 - α := by
  have hn0 : 0 < n := by omega
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hs : (0 : ℝ) < √n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn0)
  have h := (sdist_sample_std hσ hX).t_cover (sdistCenter_transpose n)
    (sdistCenter_mul_self hn0) (r := n - 1) (by omega) (sdistCenter_trace hn0)
    (sdistCenter_const hn0 (n : ℝ)⁻¹) (s := (√n)⁻¹) (inv_pos.2 hs)
    (by rw [sdist_mean_dot_self hn0, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]) hα ht
  rw [← h]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  rw [sdist_mean_dot, descSampleSd, descSampleVar_affine hn0 hσ'.ne' μ,
    descMean_affine hn0 hσ'.ne' μ fun i => X i ω, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hσ'.le, abs_le]
  set M := descMean fun i => (X i ω - μ) / σ
  set S := √((fun i => (X i ω - μ) / σ) ⬝ᵥ (sdistCenter n *ᵥ fun i => (X i ω - μ) / σ) /
    ((n - 1 : ℕ) : ℝ))
  have e : t * (σ * S) / √n = σ * (t * (√n)⁻¹ * S) := by
    rw [div_eq_mul_inv]
    ring
  rw [e]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · exact le_of_mul_le_mul_left (by linarith) hσ'
    · exact le_of_mul_le_mul_left (by linarith) hσ'
  · rintro ⟨h1, h2⟩
    have h3 := mul_le_mul_of_nonneg_left h1 hσ'.le
    have h4 := mul_le_mul_of_nonneg_left h2 hσ'.le
    constructor <;> linarith

/-- Let `(X_1, Y_1), ..., (X_n, Y_n)` be i.i.d. pairs such that the differences
`D_i = Y_i - X_i` have the law `N(δ, σ_D²)`. Then `D̄ ± t_{n-1,α/2} S_D / √n` is a confidence
interval for `δ = E(Y_1 - X_1)` with the exact level `1 - α`, where `S_D` is the sample standard
deviation of the differences.

In Lean: `n ≥ 2` and `σ_D > 0`, and `t` is a number with `P(T > t) = α/2` for `T ∼ t(n - 1)`.
The pairs are independent, and all the differences have the law `N(δ, σ_D²)`. The first part is
`δ = E(Y_i - X_i)`. -/
@[book "prop:cint-paired"]
theorem cint_paired {n : ℕ} (hn : 2 ≤ n) {X Y : Fin n → Ω → ℝ} {δ : ℝ} {σ : ℝ≥0} (hσ : σ ≠ 0)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hi : iIndepFun (fun i ω => (X i ω, Y i ω)) P)
    (hl : ∀ i, P.map (fun ω => Y i ω - X i ω) = gaussianReal δ (σ ^ 2)) {t α : ℝ} (hα : α < 1)
    (ht : (sdistT (n - 1)).real (Set.Ioi t) = α / 2) :
    (∀ i, ∫ ω, (Y i ω - X i ω) ∂P = δ) ∧
    P.real {ω | δ ∈ Set.Icc
      ((descMean fun i => Y i ω - X i ω) - t * (descSampleSd fun i => Y i ω - X i ω) / √n)
      ((descMean fun i => Y i ω - X i ω) + t * (descSampleSd fun i => Y i ω - X i ω) / √n)} =
        1 - α := by
  have hd : ∀ i, Measurable fun ω => Y i ω - X i ω := fun i => (hY i).sub (hX i)
  refine ⟨fun i => ?_, ?_⟩
  · exact (HasLaw.integral_eq ⟨(hd i).aemeasurable, hl i⟩).trans integral_id_gaussianReal
  · exact cint_t_interval hn hσ ⟨hd, hi.comp (fun _ p => p.2 - p.1) fun _ => by fun_prop, hl⟩ hα ht

/-- The event behind the two-sample `t` interval and the normal prediction interval. -/
theorem cint_two_sample_aux {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : 3 ≤ m + n)
    {X : Fin m → Ω → ℝ} {Y : Fin n → Ω → ℝ} {μ₁ μ₂ : ℝ} {σ : ℝ≥0} (hσ : σ ≠ 0)
    (hi : iIndepFun (Sum.elim X Y) P) (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (lX : ∀ i, P.map (X i) = gaussianReal μ₁ (σ ^ 2))
    (lY : ∀ j, P.map (Y j) = gaussianReal μ₂ (σ ^ 2)) {t α : ℝ} (hα : α < 1)
    (ht : (sdistT (m + n - 2)).real (Set.Ioi t) = α / 2) :
    P.real {ω | |(descMean fun i => X i ω) - (descMean fun j => Y j ω) - (μ₁ - μ₂)| ≤
      t * √(((m - 1 : ℕ) * (descSampleVar fun i => X i ω) +
        (n - 1 : ℕ) * (descSampleVar fun j => Y j ω)) / (m + n - 2 : ℕ)) *
        √(1 / m + 1 / n)} = 1 - α := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hr : m - 1 + (n - 1) = m + n - 2 := by omega
  obtain ⟨Z, A, c, h, h1, h2, h3, h4, h5, h6, h7⟩ := sdist_two_sample hm hn hσ hi hX hY lX lY
  rw [hr] at h3
  have hs : 0 < √(1 / m + 1 / n : ℝ) := Real.sqrt_pos.2 (by positivity)
  rw [← h.t_cover h1 h2 (by omega) h3 h4 hs h5 hα ht]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [h6, h7, add_sub_cancel_left, mul_div_assoc, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hσ'.le, abs_mul, abs_of_pos hσ']
  have e : ∀ S s : ℝ, t * (σ * S) * s = σ * (t * s * S) := fun S s => by ring
  rw [e]
  exact mul_le_mul_iff_right₀ hσ'

/-- Let `X_1, ..., X_m` and `Y_1, ..., Y_n` be independent samples from `N(μ_1, σ²)` and
`N(μ_2, σ²)`, and let `S_p` be the square root of the pooled variance
`S_p² = ((m - 1) S_X² + (n - 1) S_Y²) / (m + n - 2)`. Under these assumptions, with
`m, n ≥ 2`, `X̄ - Ȳ ± t_{m+n-2, α/2} S_p √(1/m + 1/n)` is a confidence interval for `μ_1 - μ_2`
with the exact level `1 - α`.

In Lean: `t` is a number with `P(T > t) = α/2` for `T ∼ t(m + n - 2)`, and `σ > 0`. -/
@[book "thm:cint-two-sample-t"]
theorem cint_two_sample_t {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {X : Fin m → Ω → ℝ}
    {Y : Fin n → Ω → ℝ} {μ₁ μ₂ : ℝ} {σ : ℝ≥0} (hσ : σ ≠ 0) (hi : iIndepFun (Sum.elim X Y) P)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (lX : ∀ i, P.map (X i) = gaussianReal μ₁ (σ ^ 2))
    (lY : ∀ j, P.map (Y j) = gaussianReal μ₂ (σ ^ 2)) {t α : ℝ} (hα : α < 1)
    (ht : (sdistT (m + n - 2)).real (Set.Ioi t) = α / 2) {Sp : Ω → ℝ}
    (hS : ∀ ω, Sp ω = √(((m - 1 : ℕ) * (descSampleVar fun i => X i ω) +
      (n - 1 : ℕ) * (descSampleVar fun j => Y j ω)) / (m + n - 2 : ℕ))) :
    P.real {ω | μ₁ - μ₂ ∈ Set.Icc
      ((descMean fun i => X i ω) - (descMean fun j => Y j ω) - t * Sp ω * √(1 / m + 1 / n))
      ((descMean fun i => X i ω) - (descMean fun j => Y j ω) + t * Sp ω * √(1 / m + 1 / n))} =
        1 - α := by
  rw [← cint_two_sample_aux (by omega) (by omega) (by omega) hσ hi hX hY lX lY hα ht]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  rw [← hS, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- For an i.i.d. sample from `N(μ, σ²)` with `n ≥ 2`,
`X̄_n ± t_{n-1, α/2} S_n √(1 + 1/n)` is a prediction interval for `X_{n+1}` with the exact level
`1 - α`.

In Lean: `t` is a number with `P(T > t) = α/2` for `T ∼ t(n - 1)`. The parameter is the pair of
`μ` and `σ > 0`. The first part is the definition of a prediction interval, and the second part
gives the exact level. -/
@[book "prop:cint-prediction"]
theorem cint_prediction_normal {n : ℕ} (hn : 2 ≤ n) {t α : ℝ} (hα : α < 1)
    (ht : (sdistT (n - 1)).real (Set.Ioi t) = α / 2) :
    CintPrediction (n := n)
      (fun θ : ℝ × {σ : ℝ≥0 // σ ≠ 0} =>
        Measure.pi fun _ => gaussianReal θ.1 ((θ.2 : ℝ≥0) ^ 2))
      (fun x => descMean x - t * descSampleSd x * √(1 + 1 / n))
      (fun x => descMean x + t * descSampleSd x * √(1 + 1 / n)) α ∧
    ∀ θ : ℝ × {σ : ℝ≥0 // σ ≠ 0},
      (Measure.pi fun _ : Fin (n + 1) => gaussianReal θ.1 ((θ.2 : ℝ≥0) ^ 2)).real
        {x | descMean (Fin.init x) - t * descSampleSd (Fin.init x) * √(1 + 1 / n) ≤
            x (Fin.last n) ∧
          x (Fin.last n) ≤
            descMean (Fin.init x) + t * descSampleSd (Fin.init x) * √(1 + 1 / n)} = 1 - α := by
  rw [and_iff_right_of_imp fun h θ => (h θ).ge]
  rintro ⟨μ, σ, hσ⟩
  set G : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ => gaussianReal μ (σ ^ 2) with hG
  have hG' : (Measure.pi fun _ : Fin (n + 1) => gaussianReal μ (σ ^ 2)) = G := rfl
  obtain ⟨-, hi, hl⟩ := sdist_pi_sample (n + 1) (gaussianReal μ (σ ^ 2))
  rw [← hG] at hi hl
  have hi2 : iIndepFun (Sum.elim (fun (i : Fin n) (x : Fin (n + 1) → ℝ) => x i.castSucc)
      fun (_ : Fin 1) x => x (Fin.last n)) G := by
    have h1 := hi.precomp (g := finSumFinEquiv (m := n) (n := 1)) finSumFinEquiv.injective
    refine Eq.mp (congrArg (fun f => iIndepFun f G) ?_) h1
    funext i
    rcases i with i | j
    · rfl
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
  have h := cint_two_sample_aux (m := n) (n := 1) (by omega) one_pos (by omega) hσ hi2
    (fun i => measurable_pi_apply _) (fun _ => measurable_pi_apply _) (fun i => hl _)
    (fun _ => hl _) hα ht
  rw [← h]
  congr 1
  ext x
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n - 1 := by omega
    positivity
  have e1 : (descMean fun _ : Fin 1 => x (Fin.last n)) = x (Fin.last n) := by simp [descMean]
  have e2 : (n + 1 - 2 : ℕ) = n - 1 := by omega
  have e3 : (fun i : Fin n => x i.castSucc) = Fin.init x := rfl
  simp only [Set.mem_ofPred_eq]
  rw [e1, e2, e3, sub_self, sub_zero, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero,
    mul_div_cancel_left₀ _ hn1, Nat.cast_one, div_one, add_comm (1 / (n : ℝ)), abs_le,
    descSampleSd]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- For a sample from `N(μ, σ²)` with `n ≥ 2`,
`[(n - 1) S_n² / χ²_{n-1, α/2}, (n - 1) S_n² / χ²_{n-1, 1 - α/2}]` is a confidence interval for
`σ²` with the exact level `1 - α`. The square roots of its ends give an interval for `σ`.

In Lean: `b` is a number with `P(U > b) = α/2` and `a` is a number with `P(U > a) = 1 - α/2`,
for `U ∼ χ²(n - 1)`. -/
@[book "prop:cint-variance-interval"]
theorem cint_variance_interval {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {μ : ℝ} {σ : ℝ≥0}
    (hσ : σ ≠ 0) (hX : DescIidSample P X (gaussianReal μ (σ ^ 2))) {a b α : ℝ} (hα0 : 0 < α)
    (hα : α < 1) (hb : (sdistChiSq (n - 1)).real (Set.Ioi b) = α / 2)
    (ha : (sdistChiSq (n - 1)).real (Set.Ioi a) = 1 - α / 2) :
    P.real {ω | (σ : ℝ) ^ 2 ∈ Set.Icc ((n - 1 : ℕ) * (descSampleVar fun i => X i ω) / b)
      ((n - 1 : ℕ) * (descSampleVar fun i => X i ω) / a)} = 1 - α ∧
    P.real {ω | (σ : ℝ) ∈ Set.Icc √((n - 1 : ℕ) * (descSampleVar fun i => X i ω) / b)
      √((n - 1 : ℕ) * (descSampleVar fun i => X i ω) / a)} = 1 - α := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hk : 0 < n - 1 := by omega
  have h0 := sdistChiSq_singleton hk
  have hlt : a < b := by
    by_contra h
    have h1 := measureReal_mono (μ := sdistChiSq (n - 1)) (Set.Ioi_subset_Ioi (not_lt.1 h))
    rw [ha, hb] at h1
    linarith
  have ha0 : 0 < a := by
    by_contra h
    have h1 := measureReal_mono (μ := sdistChiSq (n - 1)) (Set.Ioi_subset_Ioi (not_lt.1 h))
    have h2 : (sdistChiSq (n - 1)).real (Set.Ioi 0) = 1 := by
      have h3 : (sdistChiSq (n - 1)).real (Set.Ici 0) = 1 := by
        rw [sdistChiSq, map_measureReal_apply (by fun_prop) measurableSet_Ici]
        have h4 : (fun z : Fin (n - 1) → ℝ => ∑ i, z i ^ 2) ⁻¹' Set.Ici 0 = Set.univ :=
          Set.eq_univ_of_forall fun z =>
            Set.mem_preimage.2 (Set.mem_Ici.2 (sum_nonneg fun i _ => sq_nonneg _))
        rw [h4, probReal_univ]
      rw [← h3]
      refine measureReal_congr ?_
      exact Ioi_ae_eq_Ici' (h0 0)
    rw [ha, h2] at h1
    linarith
  have hb0 : 0 < b := ha0.trans hlt
  have hG : (sdistChiSq (n - 1)).real (Set.Icc a b) = 1 - α := by
    have h1 : (sdistChiSq (n - 1)).real (Set.Icc a b) =
        (sdistChiSq (n - 1)).real (Set.Ioc a b) := measureReal_congr (Ioc_ae_eq_Icc' (h0 a)).symm
    have h2 := measureReal_union (μ := sdistChiSq (n - 1))
      (Set.Ioc_disjoint_Ioi (le_refl b) (a := a)) measurableSet_Ioi
    rw [Set.Ioc_union_Ioi_eq_Ioi hlt.le, ha, hb] at h2
    rw [h1]
    linarith
  have hm : Measurable fun ω => (n - 1 : ℕ) * (descSampleVar fun i => X i ω) / (σ : ℝ) ^ 2 := by
    have := hX.1
    unfold descSampleVar descMean
    fun_prop
  have key : P.real {ω | (σ : ℝ) ^ 2 ∈ Set.Icc ((n - 1 : ℕ) * (descSampleVar fun i => X i ω) / b)
      ((n - 1 : ℕ) * (descSampleVar fun i => X i ω) / a)} = 1 - α := by
    rw [← hG, ← (sdist_normal_sample hn hσ hX).2.1, map_measureReal_apply hm measurableSet_Icc]
    congr 1
    ext ω
    have h2 : (0 : ℝ) < (σ : ℝ) ^ 2 := by positivity
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
    rw [div_le_iff₀ hb0, le_div_iff₀ ha0, le_div_iff₀ h2, div_le_iff₀ h2, and_comm,
      mul_comm a, mul_comm b]
  refine ⟨key, ?_⟩
  rw [← key]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  rw [Real.sqrt_le_left hσ'.le, Real.le_sqrt' hσ']

end Normal

/-- Write `z = z_{α/2}`. The Wilson interval is the interval with the centre and the half width
`c = (p̂ + z²/(2n)) / (1 + z²/n)`, `h = (z / (1 + z²/n)) √(p̂(1 - p̂)/n + z²/(4n²))`. It lies in
`[0, 1]`, and it is never a single point.

In Lean: `ph` is `p̂`, with `0 ≤ p̂ ≤ 1`, `n ≥ 1` and `z > 0`. -/
@[book "prop:cint-wilson-solves"]
theorem cint_wilson_solves {n : ℕ} (hn : 0 < n) {z ph : ℝ} (hz : 0 < z) (hp : ph ∈ Set.Icc 0 1)
    {c h : ℝ} (hc : c = (ph + z ^ 2 / (2 * n)) / (1 + z ^ 2 / n))
    (hh : h = z / (1 + z ^ 2 / n) * √(ph * (1 - ph) / n + z ^ 2 / (4 * n ^ 2))) :
    cintWilson n z ph = Set.Icc (c - h) (c + h) ∧ Set.Icc (c - h) (c + h) ⊆ Set.Icc 0 1 ∧
      c - h < c + h := by
  obtain ⟨hp0, hp1⟩ := hp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set w := z ^ 2 / n with hw
  have hw0 : 0 < w := by positivity
  have hr : 0 < ph * (1 - ph) / n + z ^ 2 / (4 * n ^ 2) := by
    have h1 : 0 ≤ ph * (1 - ph) / n := div_nonneg (mul_nonneg hp0 (by linarith)) hn'.le
    positivity
  have hh0 : 0 < h := by
    rw [hh]
    exact mul_pos (div_pos hz (by linarith)) (Real.sqrt_pos.2 hr)
  have hh2 : (1 + w) ^ 2 * h ^ 2 = w * (ph * (1 - ph) + w / 4) := by
    rw [hh, mul_pow, Real.sq_sqrt hr.le, hw]
    field_simp
  have hc1 : (1 + w) * c = ph + w / 2 := by
    rw [hc, hw]
    field_simp
  have hquad : ∀ p : ℝ, |p - c| ≤ h ↔ (ph - p) ^ 2 ≤ w * (p * (1 - p)) := by
    intro p
    rw [← sq_le_sq₀ (abs_nonneg _) hh0.le, sq_abs,
      ← mul_le_mul_iff_right₀ (show 0 < (1 + w) ^ 2 by positivity), hh2, ← mul_pow, mul_sub, hc1,
      ← mul_le_mul_iff_right₀ (show 0 < 1 + w by linarith) (b := (ph - p) ^ 2)]
    constructor <;> intro h1 <;> nlinarith
  have hI : ∀ p : ℝ, p ∈ Set.Icc (c - h) (c + h) ↔ |p - c| ≤ h := by
    intro p
    rw [Set.mem_Icc, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hsub : Set.Icc (c - h) (c + h) ⊆ Set.Icc 0 1 := by
    intro p h1
    have h2 := (hquad p).1 ((hI p).1 h1)
    have h3 : 0 ≤ p * (1 - p) := by
      by_contra h4
      have h5 := mul_neg_of_pos_of_neg hw0 (not_le.1 h4)
      linarith [sq_nonneg (ph - p)]
    constructor
    · by_contra h4
      nlinarith [not_le.1 h4]
    · by_contra h4
      nlinarith [not_le.1 h4]
  refine ⟨?_, hsub, by linarith⟩
  have key : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      |ph - p| ≤ z * √(p * (1 - p) / n) ↔ (ph - p) ^ 2 ≤ w * (p * (1 - p)) := by
    rintro p ⟨h1, h2⟩
    have h3 : 0 ≤ p * (1 - p) / n := div_nonneg (mul_nonneg h1 (by linarith)) hn'.le
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, Real.sq_sqrt h3, hw]
    exact iff_of_eq (by ring_nf)
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    exact (hI p).2 ((hquad p).2 ((key p h1).1 h2))
  · intro h1
    exact ⟨hsub h1, (key p (hsub h1)).2 ((hquad p).1 ((hI p).1 h1))⟩

end

section

open scoped ENNReal

/-! ### The coverage of the Clopper-Pearson interval -/

section ClopperPearson

/-- The mass `C(n, k) p^k (1 - p)^(n - k)` of the binomial law. -/
def cintBinomMass (n : ℕ) (p : ℝ) (k : ℕ) : ℝ := (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

theorem cintBinomMass_nonneg (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    0 ≤ cintBinomMass n p k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
    (pow_nonneg (sub_nonneg.2 hp.2) _)

theorem cintBinomMass_sum (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), cintBinomMass n p k = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  exact Finset.sum_congr rfl fun k _ => by
    rw [cintBinomMass]
    ring

/-- The counts `x` for which `p` lies below the lower limit have a total mass of at most
`α/2`. -/
theorem cint_cp_lower {n : ℕ} {α p : ℝ} (hα : 0 < α) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∑ x ∈ (Finset.range (n + 1)).filter fun x => cintBinomTail n x p < α / 2,
      cintBinomMass n p x ≤ α / 2 := by
  set A := (Finset.range (n + 1)).filter fun x => cintBinomTail n x p < α / 2 with hA
  rcases A.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty]
    linarith
  · have h1 := (Finset.mem_filter.1 (A.min'_mem h)).2
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
      fun k _ _ => cintBinomMass_nonneg n hp k) h1.le
    have h2 := Finset.mem_range.1 (Finset.mem_filter.1 hx).1
    exact Finset.mem_Icc.2 ⟨A.min'_le x hx, by omega⟩

theorem cint_cp_upper {n : ℕ} {α p : ℝ} (hα : 0 < α) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∑ x ∈ (Finset.range (n + 1)).filter fun x => cintBinomCdf n x p < α / 2,
      cintBinomMass n p x ≤ α / 2 := by
  set A := (Finset.range (n + 1)).filter fun x => cintBinomCdf n x p < α / 2 with hA
  rcases A.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty]
    linarith
  · have h1 := (Finset.mem_filter.1 (A.max'_mem h)).2
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
      fun k _ _ => cintBinomMass_nonneg n hp k) h1.le
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (A.le_max' x hx))

/-- For every `p ∈ [0, 1]`, `P_p(p_L(X) ≤ p ≤ p_U(X)) ≥ 1 - α`.

In Lean: `X` is a variable on a probability space with the binomial masses
`P(X = x) = C(n, x) p^x (1 - p)^(n - x)`. -/
@[book "thm:cint-clopper-pearson-coverage"]
theorem cint_clopper_pearson_coverage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {α p : ℝ} (hα : 0 < α) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {X : Ω → ℕ} (hXm : Measurable X)
    (hX : ∀ x, P.real (X ⁻¹' {x}) = (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x)) :
    1 - α ≤ P.real {ω | p ∈ cintClopperPearson n α (X ω)} := by
  classical
  set A := (Finset.range (n + 1)).filter fun x => cintBinomTail n x p < α / 2 with hA
  set B := (Finset.range (n + 1)).filter fun x => cintBinomCdf n x p < α / 2 with hB
  set G := (Finset.range (n + 1)) \ (A ∪ B) with hG
  have hmem : ∀ x ∈ G, p ∈ cintClopperPearson n α x := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
    rw [Finset.mem_union, not_or] at h2
    have h3 : α / 2 ≤ cintBinomTail n x p := by
      by_contra h
      exact h2.1 (Finset.mem_filter.2 ⟨h1, not_le.1 h⟩)
    have h4 : α / 2 ≤ cintBinomCdf n x p := by
      by_contra h
      exact h2.2 (Finset.mem_filter.2 ⟨h1, not_le.1 h⟩)
    constructor
    · split_ifs
      · exact hp.1
      · exact csInf_le ⟨0, fun q hq => hq.1.1⟩ ⟨hp, h3⟩
    · split_ifs
      · exact hp.2
      · exact le_csSup ⟨1, fun q hq => hq.1.2⟩ ⟨hp, h4⟩
  have hsub : (⋃ x ∈ G, X ⁻¹' {x}) ⊆ {ω | p ∈ cintClopperPearson n α (X ω)} := by
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop,
      exists_eq_right'] at hω
    exact hmem _ hω
  have h1 : P.real (⋃ x ∈ G, X ⁻¹' {x}) = ∑ x ∈ G, cintBinomMass n p x := by
    rw [measureReal_biUnion_finset ?_ fun x _ => hXm (measurableSet_singleton x)]
    · exact Finset.sum_congr rfl fun x _ => hX x
    · intro a _ b _ hab
      exact Set.disjoint_left.2 fun ω h2 h3 => hab (h2.symm.trans h3)
  have h2 := Finset.sum_sdiff (f := cintBinomMass n p)
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) :
      A ∪ B ⊆ Finset.range (n + 1))
  rw [cintBinomMass_sum] at h2
  have h3 : ∑ x ∈ A ∪ B, cintBinomMass n p x ≤
      ∑ x ∈ A, cintBinomMass n p x + ∑ x ∈ B, cintBinomMass n p x := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => cintBinomMass_nonneg n hp x)
  have h4 := cint_cp_lower (n := n) hα hp
  have h5 := cint_cp_upper (n := n) hα hp
  have h6 := measureReal_mono (μ := P) hsub
  rw [h1] at h6
  linarith

end ClopperPearson

end

/-! ### Stabilizing the variance -/

section Stabilizing

open Filter
open scoped Topology NNReal

/-- Let `√n (θ̂_n - θ) → N(0, v(θ))` in law for every `θ`, with `v` continuous and positive. Let
`g` satisfy `g'(θ) = 1/√(v(θ))`. Then `√n (g(θ̂_n) - g(θ)) → N(0, 1)`, and
`{θ : |g(θ̂_n) - g(θ)| ≤ z_{α/2}/√n}` is a confidence set with the asymptotic level `1 - α`.

In Lean: `Θ` is the set of the parameters, `T n` is the estimator `θ̂_n`, and `g` is a measurable
function on the line. The number `z` satisfies `P(Z > z) = α/2` for `Z ∼ N(0, 1)`. The asymptotic
level `1 - α` says that the chance that the set contains `θ` tends to `1 - α` for each `θ`. The
proof does not use that `v` is continuous, so this is not an assumption. -/
@[book "prop:cint-variance-stabilizing"]
theorem cint_variance_stabilizing {Ω : Type*} [MeasurableSpace Ω] {Θ : Set ℝ}
    {P : ℝ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)] {T : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) {v g : ℝ → ℝ} (hv : ∀ θ ∈ Θ, 0 < v θ) (hgm : Measurable g)
    (hg : ∀ θ ∈ Θ, HasDerivAt g (1 / √(v θ)) θ)
    (h : ∀ θ ∈ Θ, TendstoInDistribution (fun (n : ℕ) ω => √n * (T n ω - θ)) atTop
      (fun x : ℝ => x) (fun _ => P θ) (gaussianReal 0 (v θ).toNNReal))
    {α z : ℝ} (hα : α < 1) (hz : (gaussianReal 0 1).real (Set.Ioi z) = α / 2) :
    (∀ θ ∈ Θ, TendstoInDistribution (fun (n : ℕ) ω => √n * (g (T n ω) - g θ)) atTop
      (fun x : ℝ => x) (fun _ => P θ) (gaussianReal 0 1)) ∧
    ∀ θ ∈ Θ, Tendsto (fun n : ℕ => (P θ).real
      {ω | θ ∈ {t | t ∈ Θ ∧ |g (T n ω) - g t| ≤ z / √n}}) atTop (𝓝 (1 - α)) := by
  have hA : ∀ θ ∈ Θ, TendstoInDistribution (fun (n : ℕ) ω => √n * (g (T n ω) - g θ)) atTop
      (fun x : ℝ => x) (fun _ => P θ) (gaussianReal 0 1) := fun θ hθ => by
    have h1 := sdist_delta_method (τ := NNReal.sqrt (v θ).toNNReal)
      (fun n => (hT n).aemeasurable) (h θ hθ)
      (by rw [NNReal.sq_sqrt]; exact Measure.map_id) hgm (hg θ hθ).differentiableAt
    have h2 : Real.toNNReal (deriv g θ ^ 2) * NNReal.sqrt (v θ).toNNReal ^ 2 = 1 := by
      rw [(hg θ hθ).deriv, NNReal.sq_sqrt, ← Real.toNNReal_mul (sq_nonneg _), div_pow, one_pow,
        Real.sq_sqrt (hv θ hθ).le, one_div_mul_cancel (hv θ hθ).ne', Real.toNNReal_one]
    rw [h2] at h1
    refine ⟨h1.1.forall_aemeasurable, aemeasurable_id, ?_⟩
    have e : ∀ {F : ℕ → ProbabilityMeasure ℝ} {μ₁ μ₂ : ProbabilityMeasure ℝ},
        Tendsto F atTop (𝓝 μ₂) → (μ₁ : Measure ℝ) = μ₂ → Tendsto F atTop (𝓝 μ₁) := by
      intro F μ₁ μ₂ h3 h4
      rwa [Subtype.ext h4]
    exact e h1.1.tendsto (Measure.map_id.trans h1.2.1.symm)
  refine ⟨hA, fun θ hθ => ?_⟩
  have hna : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hid : (gaussianReal 0 1).map (fun x : ℝ => x) = gaussianReal 0 1 := Measure.map_id
  have hs : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (hA θ hθ).tendsto
    (E := Set.Icc (-z) z) (by
      change (gaussianReal 0 1).map (fun x : ℝ => x) _ = 0
      rw [hid]
      refine measure_mono_null (t := {-z, z}) (fun x hx => ?_) ((Set.toFinite _).measure_zero _)
      have hx1 := isClosed_Icc.frontier_subset hx
      by_contra hx2
      have hx3 : x ≠ -z ∧ x ≠ z := by
        constructor <;> rintro rfl <;> exact hx2 (by simp)
      have hx4 : x ∈ interior (Set.Icc (-z) z) := by
        rw [interior_Icc]
        exact ⟨lt_of_le_of_ne hx1.1 hx3.1.symm, lt_of_le_of_ne hx1.2 hx3.2⟩
      exact hx.2 hx4)
  change Tendsto (fun n : ℕ => (P θ).map (fun ω => √n * (g (T n ω) - g θ)) (Set.Icc (-z) z))
    atTop (𝓝 ((gaussianReal 0 1).map (fun x : ℝ => x) (Set.Icc (-z) z))) at h1
  rw [hid] at h1
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
  have h3 : ((gaussianReal 0 1) (Set.Icc (-z) z)).toReal = 1 - α := (sdist_symm_Icc hs hα hz).2
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hm : Measurable fun ω => √(n : ℝ) * (g (T n ω) - g θ) :=
    ((hgm.comp (hT n)).sub_const _).const_mul _
  rw [Function.comp_apply, Measure.map_apply hm measurableSet_Icc]
  refine congrArg (fun A => ((P θ) A).toReal) (Set.ext fun ω => ?_)
  rw [Set.mem_preimage, Set.mem_Icc, ← abs_le, abs_mul, abs_of_pos hn0, ← le_div_iff₀' hn0]
  exact ⟨fun hx => ⟨hθ, hx⟩, fun hx => hx.2⟩

end Stabilizing

end

end Math3.P2
