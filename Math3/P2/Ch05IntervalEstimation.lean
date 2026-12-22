/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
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

Not stated here: the `t` interval, the interval for a normal variance, the two-sample `t`
interval, Welch's interval, the paired interval, the limits of the Wilson interval, the coverage
of the Clopper-Pearson interval, the Wald interval, the transform that stabilizes the variance,
the asymptotic level of the likelihood interval, and the normal prediction interval.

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

In Lean: the first sentence. The conditions on `G`, `a` and `b` are put as
`G([a, b]) = 1 - α`, which is what they give for a continuous `G`. The coverage is then
`1 - α` for every `θ`. The second sentence is not stated. -/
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

end

end Math3.P2
