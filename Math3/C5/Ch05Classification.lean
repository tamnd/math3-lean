/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Prod.Lex.Basic
import Math3.Core

/-!
# C5 Chapter 5: Classification

The statements of Chapter 5 of C5 Data Analysis. A point `X` and its class `Y` are random
variables on a probability space `(Ω, P)`, and `X` takes values in a measurable space with a
measure `μ`, such as Lebesgue measure on `ℝ^p`. The classes form a finite type `ι`, linearly
ordered when a tie between classes goes to the smallest class; two classes are `Fin 2`. The law
of `(X, Y)` is given by the functions `q_k = π_k f_k`, with `P(X ∈ A, Y = k) = ∫_A q_k dμ`, so
that the posterior `p_k(x)` is proportional to `q_k(x)`. Training points are indexed by a finite
type `o`, measurements lie in `ℝ^n` for a finite type `n`, and a design matrix `X` has the rows
`x_iᵀ` and columns indexed by a finite type `q`. Gradients and Hessians of log-likelihoods are
stated as derivatives along the lines `t ↦ β + t d`, and full column rank of `X` is the
injectivity of `b ↦ X b`.

These statements are not stated here: `prop:clf-cover-hart`, a limit theorem for the 1-NN rule
whose proof the book does not give. Of the partial statements, `thm:clf-fisher` leaves out that
at most `K - 1` eigenvalues are positive, `prop:clf-fisher-lda` takes the first Fisher
direction to be a solution of `B w = λ S_W w` with `λ ≠ 0`, as `thm:clf-fisher` gives it,
`prop:clf-softmax-hessian` leaves out that the blocks of the Hessian are the second
derivatives of `ℓ`, and `thm:clf-logistic-existence` leaves out the names complete and
quasi-complete separation.
-/

namespace Math3.C5

section BayesClf

open Finset MeasureTheory

/-! ### The Bayes classifier -/

/-- The classes `k` with the largest score `q_k(x)`. -/
noncomputable def bayesArgmaxClf {ι α : Type*} [Fintype ι] (q : ι → α → ℝ) (x : α) :
    Finset ι :=
  univ.filter fun k => ∀ l, q l x ≤ q k x

theorem bayesArgmaxClf_nonempty {ι α : Type*} [Fintype ι] [Nonempty ι] (q : ι → α → ℝ)
    (x : α) : (bayesArgmaxClf q x).Nonempty := by
  obtain ⟨k, -, hk⟩ := exists_max_image univ (fun k => q k x) univ_nonempty
  exact ⟨k, by simpa [bayesArgmaxClf] using fun l => hk l (mem_univ l)⟩

/-- The Bayes classifier: the error rate of a classifier `g` is `R(g) = P(g(X) ≠ Y)`, the
expected loss when a wrong class costs 1 and a right class costs 0. The **Bayes classifier**
`g^*` assigns to `x` a class `k` with the largest `p_k(x)`, or with the largest `π_k f_k(x)`,
which is the same; a tie goes to the smallest such `k`. Its error rate `R^* = R(g^*)` is the
**Bayes error**.

In Lean: the classes form a finite linear order `ι`, and `bayesClf q` picks the smallest class
`k` with the largest score `q_k(x)`, for any scores `q`, such as `q_k(x) = π_k f_k(x)`. The error
rate is `errRateClf`. -/
@[book "def:clf-bayes"]
noncomputable def bayesClf {ι α : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (q : ι → α → ℝ) (x : α) : ι :=
  (bayesArgmaxClf q x).min' (bayesArgmaxClf_nonempty q x)

/-- The error rate `R(g) = P(g(X) ≠ Y)` of a classifier `g`, for a random pair `(X, Y)` on a
probability space. -/
@[book "def:clf-bayes"]
noncomputable def errRateClf {Ω α ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → α)
    (Y : Ω → ι) (g : α → ι) : ENNReal :=
  P {ω | g (X ω) ≠ Y ω}

theorem bayesClf_max {ι α : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (q : ι → α → ℝ) (x : α) (l : ι) : q l x ≤ q (bayesClf q x) x := by
  have h := (bayesArgmaxClf q x).min'_mem (bayesArgmaxClf_nonempty q x)
  simp only [bayesArgmaxClf, mem_filter, mem_univ, true_and] at h
  exact h l

theorem bayesClf_eq_iff_clf {ι α : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (q : ι → α → ℝ) (x : α) (k : ι) :
    bayesClf q x = k ↔ (∀ l, q l x ≤ q k x) ∧ ∀ j, j < k → ∃ l, q j x < q l x := by
  constructor
  · rintro rfl
    refine ⟨bayesClf_max q x, fun j hj => ?_⟩
    by_contra h
    push Not at h
    have hm : j ∈ bayesArgmaxClf q x := by simpa [bayesArgmaxClf] using h
    exact absurd ((bayesArgmaxClf q x).min'_le j hm) (not_le.2 hj)
  · rintro ⟨h1, h2⟩
    have hk : k ∈ bayesArgmaxClf q x := by simpa [bayesArgmaxClf] using h1
    refine le_antisymm ((bayesArgmaxClf q x).min'_le k hk) ?_
    refine (bayesArgmaxClf q x).le_min' _ k fun j hj => ?_
    by_contra hjk
    obtain ⟨l, hl⟩ := h2 j (not_le.1 hjk)
    simp only [bayesArgmaxClf, mem_filter, mem_univ, true_and] at hj
    exact absurd (hj l) (not_le.2 hl)

theorem bayesClf_congr_clf {ι α : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (q r : ι → α → ℝ) (x : α) (h : ∀ k l, q l x ≤ q k x ↔ r l x ≤ r k x) :
    bayesClf q x = bayesClf r x := by
  rw [bayesClf_eq_iff_clf]
  have h1 := (bayesClf_eq_iff_clf r x (bayesClf r x)).1 rfl
  refine ⟨fun l => (h _ l).2 (h1.1 l), fun j hj => ?_⟩
  obtain ⟨l, hl⟩ := h1.2 j hj
  exact ⟨l, lt_of_not_ge fun h' => absurd ((h j l).1 h') (not_le.2 hl)⟩

theorem measurableSet_bayesClf {ι α : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [MeasurableSpace α] {q : ι → α → ℝ} (hq : ∀ k, Measurable (q k)) (k : ι) :
    MeasurableSet {x | bayesClf q x = k} := by
  have e : {x | bayesClf q x = k} =
      (⋂ l, {x | q l x ≤ q k x}) ∩ ⋂ j, {x | j < k → ∃ l, q j x < q l x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact bayesClf_eq_iff_clf q x k
  rw [e]
  refine (MeasurableSet.iInter fun l => measurableSet_le (hq l) (hq k)).inter
    (MeasurableSet.iInter fun j => ?_)
  by_cases hj : j < k
  · simp only [hj, true_implies, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun l => measurableSet_lt (hq j) (hq l)
  · simp [hj]

theorem lintegral_levels_clf {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : Measure α)
    {g : α → ι} (hg : ∀ k, MeasurableSet {x | g x = k}) {w : ι → α → ENNReal}
    (hw : ∀ k, Measurable (w k)) :
    ∑ k, ∫⁻ x in {x | g x = k}, w k x ∂μ = ∫⁻ x, w (g x) x ∂μ := by
  have e : (fun x => w (g x) x) = fun x => ∑ k, Set.indicator {x | g x = k} (w k) x := by
    funext x
    rw [Finset.sum_eq_single (g x)
      (fun k _ hk => Set.indicator_of_notMem (fun h => hk (Eq.symm h)) _)
      (fun h => absurd (mem_univ _) h)]
    exact (Set.indicator_of_mem (rfl : g x = g x) _).symm
  rw [e, lintegral_finsetSum _ fun k _ => (hw k).indicator (hg k)]
  exact Finset.sum_congr rfl fun k _ => (lintegral_indicator (hg k) _).symm

theorem prob_correct_clf {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    {X : Ω → α} {Y : Ω → ι} (g : α → ι)
    (hm : ∀ k, MeasurableSet (X ⁻¹' {x | g x = k} ∩ Y ⁻¹' {k})) :
    MeasurableSet {ω | g (X ω) = Y ω} ∧
      P {ω | g (X ω) = Y ω} = ∑ k, P (X ⁻¹' {x | g x = k} ∩ Y ⁻¹' {k}) := by
  have e : {ω | g (X ω) = Y ω} = ⋃ k, (X ⁻¹' {x | g x = k} ∩ Y ⁻¹' {k}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun h => ⟨_, rfl, h.symm⟩, fun ⟨k, h1, h2⟩ => h1.trans h2.symm⟩
  rw [e]
  refine ⟨MeasurableSet.iUnion hm, ?_⟩
  rw [measure_iUnion _ hm, tsum_fintype]
  intro k l hkl
  refine Set.disjoint_left.2 fun ω h1 h2 => hkl ?_
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
  exact h1.2.symm.trans h2.2

theorem errRateClf_eq {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Finite ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure α) {X : Ω → α} {Y : Ω → ι}
    (hX : Measurable X) (hY : ∀ k, MeasurableSet (Y ⁻¹' {k})) {q : ι → α → ℝ}
    (hq : ∀ k, Measurable (q k))
    (hP : ∀ k A, MeasurableSet A →
      P (X ⁻¹' A ∩ Y ⁻¹' {k}) = ∫⁻ x in A, ENNReal.ofReal (q k x) ∂μ)
    {g : α → ι} (hg : ∀ k, MeasurableSet {x | g x = k}) :
    errRateClf P X Y g = 1 - ∫⁻ x, ENNReal.ofReal (q (g x) x) ∂μ := by
  have := Fintype.ofFinite ι
  obtain ⟨hs, hc⟩ := prob_correct_clf P g fun k => (hX (hg k)).inter (hY k)
  have e : {ω | g (X ω) ≠ Y ω} = {ω | g (X ω) = Y ω}ᶜ := rfl
  rw [errRateClf, e, prob_compl_eq_one_sub hs, hc,
    ← lintegral_levels_clf μ hg fun k => (hq k).ennreal_ofReal]
  congr 1
  exact Finset.sum_congr rfl fun k _ => hP k _ (hg k)

/-- The Bayes classifier is optimal: every classifier `g` whose sets `{x : g(x) = k}` are Borel
sets has `R(g) ≥ R^*`, and `R^* = 1 - E[max_k p_k(X)]`.

In Lean: `(X, Y)` is a random pair on a probability space, with `X` in a measurable space `α`
with a measure `μ` (such as Lebesgue measure on `ℝ^p`), and `q_k = π_k f_k` is a measurable
function with `P(X ∈ A, Y = k) = ∫_A q_k dμ` for every measurable `A`. The mean
`E[max_k p_k(X)]` is written as `∫ max_k π_k f_k(x) dμ(x)`, which is the same since
`π_k f_k = p_k f`. -/
@[book "thm:clf-bayes-optimal"]
theorem bayes_optimal_clf {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ι]
    [LinearOrder ι] [Nonempty ι] (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure α)
    {X : Ω → α} {Y : Ω → ι} (hX : Measurable X) (hY : ∀ k, MeasurableSet (Y ⁻¹' {k}))
    {q : ι → α → ℝ} (hq : ∀ k, Measurable (q k))
    (hP : ∀ k A, MeasurableSet A →
      P (X ⁻¹' A ∩ Y ⁻¹' {k}) = ∫⁻ x in A, ENNReal.ofReal (q k x) ∂μ) :
    (∀ g : α → ι, (∀ k, MeasurableSet {x | g x = k}) →
      errRateClf P X Y (bayesClf q) ≤ errRateClf P X Y g) ∧
    errRateClf P X Y (bayesClf q) =
      1 - ∫⁻ x, ENNReal.ofReal (univ.sup' univ_nonempty fun k => q k x) ∂μ := by
  have hb := measurableSet_bayesClf hq
  have hmax : ∀ x, q (bayesClf q x) x = univ.sup' univ_nonempty fun k => q k x := by
    intro x
    refine le_antisymm (le_sup' (fun k => q k x) (mem_univ _)) ?_
    exact sup'_le _ _ fun l _ => bayesClf_max q x l
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [errRateClf_eq P μ hX hY hq hP hb, errRateClf_eq P μ hX hY hq hP hg]
    refine tsub_le_tsub_left (lintegral_mono fun x => ?_) _
    exact ENNReal.ofReal_le_ofReal (bayesClf_max q x (g x))
  · rw [errRateClf_eq P μ hX hY hq hP hb]
    simp_rw [hmax]

/-- The expected cost `c_1 P(g(X) = 0, Y = 1) + c_0 P(g(X) = 1, Y = 0)` of a classifier `g`
for two classes, when a class 1 called 0 costs `c_1` and a class 0 called 1 costs `c_0`. -/
noncomputable def costClf {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → α)
    (Y : Ω → Fin 2) (c₀ c₁ : ℝ) (g : α → Fin 2) : ENNReal :=
  ENNReal.ofReal c₁ * P (X ⁻¹' {x | g x = 0} ∩ Y ⁻¹' {1}) +
    ENNReal.ofReal c₀ * P (X ⁻¹' {x | g x = 1} ∩ Y ⁻¹' {0})

/-- The rule that calls `x` class 1 when `p(x) > c_0 / (c_0 + c_1)`. -/
noncomputable def costThresholdClf {α : Type*} (c₀ c₁ : ℝ) (p : α → ℝ) (x : α) : Fin 2 :=
  if c₀ / (c₀ + c₁) < p x then 1 else 0

/-- The threshold for unequal costs: the classifier with the least expected cost calls `x`
malignant when `p(x) > c_0 / (c_0 + c_1)`.

In Lean: two classes `0` and `1`; `p` is the posterior of class 1 and `f` the density of `X`
with respect to `μ`, so that `P(X ∈ A, Y = 1) = ∫_A p f dμ` and `P(X ∈ A, Y = 0) = ∫_A (1 - p) f
dμ`. The rule `costThresholdClf` has Borel level sets and an expected cost no larger than that of
any classifier with Borel level sets. -/
@[book "prop:clf-cost-threshold"]
theorem cost_threshold_clf {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) (μ : Measure α) {X : Ω → α} {Y : Ω → Fin 2} {p f : α → ℝ}
    (hp : Measurable p) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hP1 : ∀ A, MeasurableSet A →
      P (X ⁻¹' A ∩ Y ⁻¹' {1}) = ∫⁻ x in A, ENNReal.ofReal (p x * f x) ∂μ)
    (hP0 : ∀ A, MeasurableSet A →
      P (X ⁻¹' A ∩ Y ⁻¹' {0}) = ∫⁻ x in A, ENNReal.ofReal ((1 - p x) * f x) ∂μ)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    (∀ k, MeasurableSet {x | costThresholdClf c₀ c₁ p x = k}) ∧
    ∀ g : α → Fin 2, (∀ k, MeasurableSet {x | g x = k}) →
      costClf P X Y c₀ c₁ (costThresholdClf c₀ c₁ p) ≤ costClf P X Y c₀ c₁ g := by
  have h1 : MeasurableSet {x | c₀ / (c₀ + c₁) < p x} := measurableSet_lt measurable_const hp
  have hgc : ∀ k, MeasurableSet {x | costThresholdClf c₀ c₁ p x = k} := by
    intro k
    fin_cases k
    · convert h1.compl using 1
      ext x
      simp only [costThresholdClf, Set.mem_ofPred_eq, Set.mem_compl_iff]
      split_ifs with h <;> simp [h]
    · convert h1 using 1
      ext x
      simp only [costThresholdClf, Set.mem_ofPred_eq]
      split_ifs with h <;> simp [h]
  let w : Fin 2 → α → ENNReal := ![fun x => ENNReal.ofReal (c₁ * (p x * f x)),
    fun x => ENNReal.ofReal (c₀ * ((1 - p x) * f x))]
  have hw : ∀ k, Measurable (w k) := by
    intro k
    fin_cases k
    · exact (measurable_const.mul (hp.mul hf)).ennreal_ofReal
    · exact (measurable_const.mul ((measurable_const.sub hp).mul hf)).ennreal_ofReal
  have hcost : ∀ g : α → Fin 2, (∀ k, MeasurableSet {x | g x = k}) →
      costClf P X Y c₀ c₁ g = ∫⁻ x, w (g x) x ∂μ := by
    intro g hg
    rw [← lintegral_levels_clf μ hg hw, Fin.sum_univ_two, costClf, hP1 _ (hg 0), hP0 _ (hg 1)]
    congr 1
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun x => (ENNReal.ofReal_mul hc₁.le).symm
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun x => (ENNReal.ofReal_mul hc₀.le).symm
  refine ⟨hgc, fun g hg => ?_⟩
  rw [hcost _ hgc, hcost g hg]
  refine lintegral_mono fun x => ?_
  have hpos : 0 < c₀ + c₁ := by linarith
  by_cases h : c₀ / (c₀ + c₁) < p x
  · have h' : c₀ * ((1 - p x) * f x) ≤ c₁ * (p x * f x) := by
      rw [div_lt_iff₀ hpos] at h
      nlinarith [hf0 x]
    have hj : ∀ j : Fin 2, w 1 x ≤ w j x := by
      intro j
      fin_cases j
      · exact ENNReal.ofReal_le_ofReal h'
      · exact le_rfl
    simpa only [costThresholdClf, h, ↓reduceIte] using hj (g x)
  · have h' : c₁ * (p x * f x) ≤ c₀ * ((1 - p x) * f x) := by
      rw [div_lt_iff₀ hpos] at h
      nlinarith [hf0 x]
    have hj : ∀ j : Fin 2, w 0 x ≤ w j x := by
      intro j
      fin_cases j
      · exact le_rfl
      · exact ENNReal.ofReal_le_ofReal h'
    simpa only [costThresholdClf, h, ↓reduceIte] using hj (g x)

end BayesClf

section DiscriminantClf

open Finset Matrix

/-! ### Discriminant analysis -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The score `δ_k(x) = log π_k - ½ log det Σ_k - ½ (x - μ_k)ᵀ Σ_k⁻¹ (x - μ_k)` of a Gaussian
class with prior `π_k`, mean `μ_k` and covariance `Σ_k`. -/
noncomputable def gaussScoreClf (pr : ℝ) (m : n → ℝ) (S : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  Real.log pr - Real.log S.det / 2 - (x - m) ⬝ᵥ S⁻¹ *ᵥ (x - m) / 2

/-- The linear score `δ_k(x) = xᵀ Σ⁻¹ μ_k - ½ μ_kᵀ Σ⁻¹ μ_k + log π_k`. -/
noncomputable def linScoreClf (pr : ℝ) (m : n → ℝ) (S : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ S⁻¹ *ᵥ m - m ⬝ᵥ S⁻¹ *ᵥ m / 2 + Real.log pr

/-- The normal density `(2π)^(-p/2) (det Σ)^(-1/2) exp(-½ (x - μ)ᵀ Σ⁻¹ (x - μ))` on `ℝ^p`. -/
noncomputable def gaussDensityClf (m : n → ℝ) (S : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
    Real.exp (-((x - m) ⬝ᵥ S⁻¹ *ᵥ (x - m)) / 2)

omit [DecidableEq n] in
theorem quad_symm_clf {A : Matrix n n ℝ} (hA : Aᵀ = A) (u v : n → ℝ) :
    u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

theorem inv_transpose_clf {S : Matrix n n ℝ} (hS : S.PosDef) : (S⁻¹)ᵀ = S⁻¹ := by
  have h : Sᵀ = S := by
    have := hS.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  rw [transpose_nonsing_inv, h]

theorem gaussDensityClf_pos {S : Matrix n n ℝ} (hS : S.PosDef) (m x : n → ℝ) :
    0 < gaussDensityClf m S x := by
  unfold gaussDensityClf
  have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos h2 _) (Real.rpow_pos_of_pos hS.det_pos _))
    (Real.exp_pos _)

theorem log_gauss_clf {pr : ℝ} (hpr : 0 < pr) {S : Matrix n n ℝ} (hS : S.PosDef)
    (m x : n → ℝ) :
    Real.log (pr * gaussDensityClf m S x) = linScoreClf pr m S x - Real.log S.det / 2 -
      x ⬝ᵥ S⁻¹ *ᵥ x / 2 - Fintype.card n / 2 * Real.log (2 * Real.pi) := by
  have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have hd := hS.det_pos
  have hsym := quad_symm_clf (inv_transpose_clf hS) x m
  rw [Real.log_mul hpr.ne' (gaussDensityClf_pos hS m x).ne']
  unfold gaussDensityClf linScoreClf
  rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos h2 _) (Real.rpow_pos_of_pos hd _)).ne'
      (Real.exp_pos _).ne',
    Real.log_mul (Real.rpow_pos_of_pos h2 _).ne' (Real.rpow_pos_of_pos hd _).ne',
    Real.log_rpow h2, Real.log_rpow hd, Real.log_exp]
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct]
  ring_nf
  linarith

/-- A common covariance gives linear boundaries: suppose that all classes have the same
covariance `Σ`. Then the Bayes classifier picks a class `k` with the largest
`δ_k(x) = xᵀ Σ⁻¹ μ_k - ½ μ_kᵀ Σ⁻¹ μ_k + log π_k`, an affine function of `x`. If `μ_k ≠ μ_l`, the
set where classes `k` and `l` tie is a hyperplane. For two classes the log odds are
`log (p_1(x) / p_0(x)) = wᵀ x + c` with `w = Σ⁻¹ (μ_1 - μ_0)` and
`c = log (π_1 / π_0) - ½ (μ_1 + μ_0)ᵀ w`.

In Lean: the classes form a finite linear order `ι`, the class `k` has the prior `π_k > 0` and
the normal density `gaussDensityClf` with mean `μ_k` and positive definite covariance `Σ`. The
tie set is `{x : π_k f_k(x) = π_l f_l(x)}`, and the log odds are written for any two classes
`k`, `l` as `log (π_k f_k(x) / (π_l f_l(x)))`, which is `log (p_k(x) / p_l(x))`. -/
@[book "thm:clf-lda-linear"]
theorem lda_linear_clf {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {pr : ι → ℝ}
    (hpr : ∀ k, 0 < pr k) (m : ι → n → ℝ) {S : Matrix n n ℝ} (hS : S.PosDef) :
    (∀ x, bayesClf (fun k x => pr k * gaussDensityClf (m k) S x) x =
      bayesClf (fun k x => linScoreClf (pr k) (m k) S x) x) ∧
    (∀ k l, m k ≠ m l → ∃ (w : n → ℝ) (c : ℝ), w ≠ 0 ∧
      {x | pr k * gaussDensityClf (m k) S x = pr l * gaussDensityClf (m l) S x} =
        {x | w ⬝ᵥ x = c}) ∧
    ∀ k l x, Real.log (pr k * gaussDensityClf (m k) S x / (pr l * gaussDensityClf (m l) S x)) =
      S⁻¹ *ᵥ (m k - m l) ⬝ᵥ x +
        (Real.log (pr k / pr l) - (m k + m l) ⬝ᵥ S⁻¹ *ᵥ (m k - m l) / 2) := by
  have hpos : ∀ k x, 0 < pr k * gaussDensityClf (m k) S x :=
    fun k x => mul_pos (hpr k) (gaussDensityClf_pos hS (m k) x)
  have hsym := quad_symm_clf (inv_transpose_clf hS)
  have hlog : ∀ k l x, Real.log (pr k * gaussDensityClf (m k) S x) -
      Real.log (pr l * gaussDensityClf (m l) S x) =
        linScoreClf (pr k) (m k) S x - linScoreClf (pr l) (m l) S x := by
    intro k l x
    rw [log_gauss_clf (hpr k) hS, log_gauss_clf (hpr l) hS]
    ring
  have hdiff : ∀ k l x, linScoreClf (pr k) (m k) S x - linScoreClf (pr l) (m l) S x =
      S⁻¹ *ᵥ (m k - m l) ⬝ᵥ x +
        (Real.log (pr k / pr l) - (m k + m l) ⬝ᵥ S⁻¹ *ᵥ (m k - m l) / 2) := by
    intro k l x
    unfold linScoreClf
    rw [Real.log_div (hpr k).ne' (hpr l).ne', dotProduct_comm (S⁻¹ *ᵥ (m k - m l)) x]
    simp only [mulVec_sub, dotProduct_sub, add_dotProduct]
    have := hsym (m k) (m l)
    ring_nf
    linarith
  refine ⟨fun x => ?_, fun k l hkl => ?_, fun k l x => ?_⟩
  · refine bayesClf_congr_clf _ _ x fun k l => ?_
    rw [← Real.log_le_log_iff (hpos l x) (hpos k x), ← sub_nonneg, hlog, sub_nonneg]
  · refine ⟨S⁻¹ *ᵥ (m k - m l),
      -(Real.log (pr k / pr l) - (m k + m l) ⬝ᵥ S⁻¹ *ᵥ (m k - m l) / 2), ?_, ?_⟩
    · intro h0
      have hu : IsUnit S.det := hS.det_pos.ne'.isUnit
      apply hkl
      have : m k - m l = 0 := by
        rw [← one_mulVec (m k - m l), ← mul_nonsing_inv S hu, ← mulVec_mulVec, h0, mulVec_zero]
      exact sub_eq_zero.1 this
    · ext x
      simp only [Set.mem_ofPred_eq]
      have e1 : pr k * gaussDensityClf (m k) S x = pr l * gaussDensityClf (m l) S x ↔
          Real.log (pr k * gaussDensityClf (m k) S x) -
            Real.log (pr l * gaussDensityClf (m l) S x) = 0 := by
        rw [sub_eq_zero]
        exact (Real.log_injOn_pos.eq_iff (hpos k x) (hpos l x)).symm
      rw [e1, hlog, hdiff]
      constructor <;> intro h <;> linarith
  · rw [Real.log_div (hpos k x).ne' (hpos l x).ne', hlog, hdiff]

end DiscriminantClf

section FisherClf

open Finset Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Plug-in rules and Fisher's discriminant -/

section Data

variable {o ι : Type*} [Fintype o] [Fintype ι] [DecidableEq ι]

/-- The number `n_k` of training points of class `k`. -/
def classCountClf (y : o → ι) (k : ι) : ℕ := #{i | y i = k}

/-- The class mean `μ̂_k = (1/n_k) ∑_{y_i = k} x_i`. -/
noncomputable def classMeanClf (x : o → n → ℝ) (y : o → ι) (k : ι) : n → ℝ :=
  ((classCountClf y k : ℝ))⁻¹ • ∑ i with y i = k, x i

/-- The class sample covariance `Σ̂_k`, with divisor `n_k - 1`. -/
noncomputable def classCovClf (x : o → n → ℝ) (y : o → ι) (k : ι) : Matrix n n ℝ :=
  ((classCountClf y k : ℝ) - 1)⁻¹ •
    ∑ i with y i = k, vecMulVec (x i - classMeanClf x y k) (x i - classMeanClf x y k)

/-- The pooled covariance `Σ̂ = (1/(n - K)) ∑_k (n_k - 1) Σ̂_k`. -/
noncomputable def pooledCovClf (x : o → n → ℝ) (y : o → ι) : Matrix n n ℝ :=
  ((Fintype.card o : ℝ) - Fintype.card ι)⁻¹ •
    ∑ k, ((classCountClf y k : ℝ) - 1) • classCovClf x y k

/-- The within-class matrix `S_W = ∑_k ∑_{y_i = k} (x_i - μ̂_k)(x_i - μ̂_k)ᵀ`. -/
noncomputable def withinScatterClf (x : o → n → ℝ) (y : o → ι) : Matrix n n ℝ :=
  ∑ k, ∑ i with y i = k, vecMulVec (x i - classMeanClf x y k) (x i - classMeanClf x y k)

/-- The between-class matrix `B = ∑_k n_k (μ̂_k - x̄)(μ̂_k - x̄)ᵀ`, with `x̄` the mean of all
points. -/
noncomputable def betweenScatterClf (x : o → n → ℝ) (y : o → ι) : Matrix n n ℝ :=
  ∑ k, (classCountClf y k : ℝ) • vecMulVec
    (classMeanClf x y k - (Fintype.card o : ℝ)⁻¹ • ∑ i, x i)
    (classMeanClf x y k - (Fintype.card o : ℝ)⁻¹ • ∑ i, x i)

omit [Fintype n] [DecidableEq n] [Fintype ι] in
theorem sum_class_clf (x : o → n → ℝ) (y : o → ι) {k : ι} (hk : classCountClf y k ≠ 0) :
    ∑ i with y i = k, x i = (classCountClf y k : ℝ) • classMeanClf x y k := by
  rw [classMeanClf, smul_inv_smul₀ (Nat.cast_ne_zero.2 hk)]

omit [Fintype n] [DecidableEq n] in
/-- The within-class matrix is `(n - K) Σ̂` when every class has at least two points. -/
theorem withinScatter_eq_clf [Nonempty ι] (x : o → n → ℝ) (y : o → ι)
    (h2 : ∀ k, 2 ≤ classCountClf y k) :
    withinScatterClf x y = ((Fintype.card o : ℝ) - Fintype.card ι) • pooledCovClf x y := by
  have hN : (Fintype.card o : ℝ) = ∑ k, (classCountClf y k : ℝ) := by
    rw [← Nat.cast_sum, Fintype.card, card_eq_sum_card_fiberwise (f := y) (t := univ)
      (fun _ _ => mem_univ _)]
    rfl
  have hK : (Fintype.card ι : ℝ) < Fintype.card o := by
    rw [hN, Fintype.card, ← Nat.cast_sum, Nat.cast_lt, card_eq_sum_ones]
    refine sum_lt_sum (fun k _ => by linarith [h2 k]) ?_
    obtain ⟨k⟩ := ‹Nonempty ι›
    exact ⟨k, mem_univ _, by linarith [h2 k]⟩
  rw [pooledCovClf, smul_inv_smul₀ (sub_ne_zero.2 hK.ne'), withinScatterClf]
  refine sum_congr rfl fun k _ => ?_
  have h1 : (classCountClf y k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ classCountClf y k := by exact_mod_cast h2 k
    linarith
  rw [classCovClf, smul_smul, mul_inv_cancel₀ h1, one_smul]

/-- The plug-in score `log π̂_k - ½ log det Σ - ½ (x - μ̂_k)ᵀ Σ⁻¹ (x - μ̂_k)` with the
covariance `Σ`. -/
noncomputable def plugScoreClf (x : o → n → ℝ) (y : o → ι) (S : Matrix n n ℝ) (k : ι)
    (z : n → ℝ) : ℝ :=
  Real.log ((classCountClf y k : ℝ) / Fintype.card o) - Real.log S.det / 2 -
    (z - classMeanClf x y k) ⬝ᵥ S⁻¹ *ᵥ (z - classMeanClf x y k) / 2

/-- Linear and quadratic discriminant analysis: **linear discriminant analysis** (**LDA**) is
the classifier that picks the largest score `log π_k - ½ log det Σ_k - ½ (x - μ_k)ᵀ Σ_k⁻¹
(x - μ_k)` with `π_k`, `μ_k` and every `Σ_k` replaced by `π̂_k`, `μ̂_k` and the pooled `Σ̂`.

In Lean: the training points `x_i ∈ ℝ^p` and their classes `y_i` are indexed by a finite type
`o`; a tie goes to the smallest class, as for `bayesClf`. -/
@[book "def:clf-lda"]
noncomputable def ldaClf [LinearOrder ι] [Nonempty ι] (x : o → n → ℝ) (y : o → ι)
    (z : n → ℝ) : ι :=
  (univ.filter fun k => ∀ l, plugScoreClf x y (pooledCovClf x y) l z ≤
    plugScoreClf x y (pooledCovClf x y) k z).min' (by
      obtain ⟨k, -, hk⟩ := exists_max_image univ
        (fun k => plugScoreClf x y (pooledCovClf x y) k z) univ_nonempty
      exact ⟨k, by simpa using fun l => hk l (mem_univ l)⟩)

/-- **Quadratic discriminant analysis** (**QDA**) picks the largest score `log π̂_k -
½ log det Σ̂_k - ½ (x - μ̂_k)ᵀ Σ̂_k⁻¹ (x - μ̂_k)`, with the class covariances `Σ̂_k`; a tie goes to
the smallest class. -/
@[book "def:clf-lda"]
noncomputable def qdaClf [LinearOrder ι] [Nonempty ι] (x : o → n → ℝ) (y : o → ι)
    (z : n → ℝ) : ι :=
  (univ.filter fun k => ∀ l, plugScoreClf x y (classCovClf x y l) l z ≤
    plugScoreClf x y (classCovClf x y k) k z).min' (by
      obtain ⟨k, -, hk⟩ := exists_max_image univ
        (fun k => plugScoreClf x y (classCovClf x y k) k z) univ_nonempty
      exact ⟨k, by simpa using fun l => hk l (mem_univ l)⟩)

end Data

/-- Fisher's criterion `J(w) = wᵀ B w / wᵀ S_W w`. -/
@[book "def:clf-fisher"]
noncomputable def fisherCritClf (B SW : Matrix n n ℝ) (w : n → ℝ) : ℝ :=
  (w ⬝ᵥ B *ᵥ w) / (w ⬝ᵥ SW *ᵥ w)

/-- Fisher's linear discriminant: let `S_W` be positive definite. For `w ≠ 0`, put
`J(w) = wᵀ B w / wᵀ S_W w`. **Fisher's linear discriminant** is a direction `w_1` that maximizes
`J`. For `j > 1`, the direction `w_j` maximizes `J` among the `w ≠ 0` with `wᵀ S_W w_i = 0` for
all `i < j`. The values `w_jᵀ x` are the discriminant coordinates of `x`.

In Lean: `IsFisherDirClf B S_W W w` says that `w ≠ 0` is `S_W`-orthogonal to the earlier
directions in the set `W` and maximizes `J` among such vectors; `w_1` has `W = ∅`. -/
@[book "def:clf-fisher"]
def IsFisherDirClf (B SW : Matrix n n ℝ) (W : Set (n → ℝ)) (w : n → ℝ) : Prop :=
  w ≠ 0 ∧ (∀ u ∈ W, w ⬝ᵥ SW *ᵥ u = 0) ∧
    ∀ v : n → ℝ, v ≠ 0 → (∀ u ∈ W, v ⬝ᵥ SW *ᵥ u = 0) → fisherCritClf B SW v ≤ fisherCritClf B SW w

omit [DecidableEq n] in
theorem bilin_clf (L C : Matrix n n ℝ) (a b : n → ℝ) :
    a ⬝ᵥ (L * C * Lᵀ) *ᵥ b = Lᵀ *ᵥ a ⬝ᵥ C *ᵥ (Lᵀ *ᵥ b) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

/-- Fisher's directions solve a generalized eigenproblem: let `S_W = L Lᵀ` be the Cholesky
factorization, and let `C = L⁻¹ B L⁻ᵀ` have eigenvalues `λ_1 ≥ ⋯ ≥ λ_p ≥ 0` with orthonormal
eigenvectors `v_1, …, v_p`. Then `w_j = L⁻ᵀ v_j` satisfies `B w_j = λ_j S_W w_j` and
`J(w_j) = λ_j`, and `w_j` is a `j`-th direction of Fisher's discriminant. At most `K - 1` of the
`λ_j` are positive.

In Lean: `L` is any invertible matrix with `S_W = L Lᵀ`, the eigenvectors are indexed by a
finite linear order `n` with as many elements as the dimension, and the eigenvalues are
antitone. The `j`-th direction maximizes `J` among the `w ≠ 0` that are `S_W`-orthogonal to the
`w_i` with `i < j`. The count of positive eigenvalues is left out. -/
@[book "thm:clf-fisher"]
theorem fisher_eigen_clf [LinearOrder n] {B SW L : Matrix n n ℝ} (hL : IsUnit L.det)
    (hSW : SW = L * Lᵀ) {v : n → n → ℝ} (hv : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0)
    {lam : n → ℝ} (hC : ∀ j, (L⁻¹ * B * (L⁻¹)ᵀ) *ᵥ v j = lam j • v j) (hlam : Antitone lam)
    (j : n) :
    B *ᵥ ((L⁻¹)ᵀ *ᵥ v j) = lam j • SW *ᵥ ((L⁻¹)ᵀ *ᵥ v j) ∧
    fisherCritClf B SW ((L⁻¹)ᵀ *ᵥ v j) = lam j ∧
    IsFisherDirClf B SW {u | ∃ i < j, u = (L⁻¹)ᵀ *ᵥ v i} ((L⁻¹)ᵀ *ᵥ v j) := by
  set C := L⁻¹ * B * (L⁻¹)ᵀ with hCdef
  have h1 : L * L⁻¹ = 1 := mul_nonsing_inv L hL
  have h2 : Lᵀ * (L⁻¹)ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul L hL, transpose_one]
  have hB : B = L * C * Lᵀ := by
    have h3 : (L⁻¹)ᵀ * Lᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    rw [hCdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h3,
      Matrix.mul_one]
  have hSW' : SW = L * 1 * Lᵀ := by rw [hSW, Matrix.mul_one]
  have hu : ∀ a, Lᵀ *ᵥ ((L⁻¹)ᵀ *ᵥ a) = a := fun a => by rw [mulVec_mulVec, h2, one_mulVec]
  have hne : ∀ a, a ≠ 0 → Lᵀ *ᵥ a ≠ 0 := by
    intro a ha h0
    apply ha
    have h3 : (L⁻¹)ᵀ * Lᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    rw [← one_mulVec a, ← h3, ← mulVec_mulVec, h0, mulVec_zero]
  have hvv : ∀ i, v i ⬝ᵥ v i = 1 := fun i => by simp [hv]
  have hv0 : ∀ i, v i ≠ 0 := fun i h0 => by simpa [h0] using hvv i
  -- the forms in the coordinates `u = Lᵀ w`
  have hBq : ∀ a, a ⬝ᵥ B *ᵥ a = Lᵀ *ᵥ a ⬝ᵥ C *ᵥ (Lᵀ *ᵥ a) := fun a => by rw [hB, bilin_clf]
  have hSq : ∀ a b, a ⬝ᵥ SW *ᵥ b = Lᵀ *ᵥ a ⬝ᵥ Lᵀ *ᵥ b := fun a b => by
    rw [hSW', bilin_clf, one_mulVec]
  have hJ : ∀ a, fisherCritClf B SW a =
      (Lᵀ *ᵥ a ⬝ᵥ C *ᵥ (Lᵀ *ᵥ a)) / (Lᵀ *ᵥ a ⬝ᵥ Lᵀ *ᵥ a) := fun a => by
    rw [fisherCritClf, hBq, hSq]
  have hJj : fisherCritClf B SW ((L⁻¹)ᵀ *ᵥ v j) = lam j := by
    rw [hJ, hu, hC, dotProduct_smul, hvv, smul_eq_mul, mul_one, div_one]
  -- completeness of the orthonormal eigenvectors
  let V : Matrix n n ℝ := Matrix.of fun i a => v i a
  have hVV : V * Vᵀ = 1 := by
    ext i k
    simpa [V, Matrix.mul_apply, dotProduct, Matrix.one_apply] using hv i k
  have hVV' : Vᵀ * V = 1 := mul_eq_one_comm.1 hVV
  have hexp : ∀ u : n → ℝ, u = ∑ i, (v i ⬝ᵥ u) • v i := by
    intro u
    have e : u = Vᵀ *ᵥ (V *ᵥ u) := by rw [mulVec_mulVec, hVV', one_mulVec]
    conv_lhs => rw [e]
    ext a
    simp [V, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  refine ⟨?_, hJj, ?_, ?_, ?_⟩
  · rw [hB, hSW]
    simp only [← mulVec_mulVec]
    rw [hu, hC, mulVec_smul]
  · intro h0
    exact hv0 j (by rw [← hu (v j), h0, mulVec_zero])
  · rintro u ⟨i, hi, rfl⟩
    rw [hSq, hu, hu, hv]
    simp [hi.ne']
  · intro z hz horth
    set u := Lᵀ *ᵥ z with hudef
    have hu0 : u ≠ 0 := hne z hz
    have hc : ∀ i, i < j → v i ⬝ᵥ u = 0 := by
      intro i hi
      have := horth _ ⟨i, hi, rfl⟩
      rw [hSq, hu, dotProduct_comm] at this
      exact this
    have hCu : u ⬝ᵥ C *ᵥ u = ∑ i, lam i * (v i ⬝ᵥ u) ^ 2 := by
      have e : C *ᵥ u = ∑ i, ((v i ⬝ᵥ u) * lam i) • v i := by
        conv_lhs => rw [hexp u]
        rw [mulVec_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mulVec_smul, hC, smul_smul]
      rw [e, dotProduct_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm u (v i)]
      ring
    have huu : u ⬝ᵥ u = ∑ i, (v i ⬝ᵥ u) ^ 2 := by
      calc u ⬝ᵥ u = u ⬝ᵥ ∑ i, (v i ⬝ᵥ u) • v i := by rw [← hexp u]
        _ = ∑ i, (v i ⬝ᵥ u) ^ 2 := by
          rw [dotProduct_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [dotProduct_smul, smul_eq_mul, dotProduct_comm u (v i)]
          ring
    have hpos : 0 < u ⬝ᵥ u := by
      rw [huu]
      refine lt_of_le_of_ne (sum_nonneg fun i _ => sq_nonneg _) (Ne.symm ?_)
      intro h0
      apply hu0
      rw [hexp u]
      refine sum_eq_zero fun i _ => ?_
      have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i ⬝ᵥ u)).1 h0 i (mem_univ _)
      rw [pow_eq_zero_iff two_ne_zero |>.1 this, zero_smul]
    rw [hJ, hJj, ← hudef, div_le_iff₀ hpos, hCu, huu, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i < j
    · simp [hc i hi]
    · exact mul_le_mul_of_nonneg_right (hlam (not_lt.1 hi)) (sq_nonneg _)

/-- Fisher and LDA agree for two classes: let `K = 2` and `d = μ̂_1 - μ̂_0 ≠ 0`. Then
`B = (n_0 n_1 / n) d dᵀ`, and `w_1` is a multiple of `S_W⁻¹ d`, which is a multiple of the LDA
normal `Σ̂⁻¹ (μ̂_1 - μ̂_0)`.

In Lean: both classes are nonempty. A direction `w` with `B w = λ S_W w` and `λ ≠ 0`, as
`thm:clf-fisher` gives for `w_1`, is a multiple of `S_W⁻¹ d` when `S_W` is invertible; and
`S_W = (n - 2) Σ̂` when both classes have at least two points. -/
@[book "prop:clf-fisher-lda"]
theorem fisher_lda_clf {o : Type*} [Fintype o] (x : o → n → ℝ) (y : o → Fin 2)
    (h0 : classCountClf y 0 ≠ 0) (h1 : classCountClf y 1 ≠ 0) :
    betweenScatterClf x y = ((classCountClf y 0 : ℝ) * classCountClf y 1 / Fintype.card o) •
      vecMulVec (classMeanClf x y 1 - classMeanClf x y 0)
        (classMeanClf x y 1 - classMeanClf x y 0) ∧
    (IsUnit (withinScatterClf x y).det → ∀ (w : n → ℝ) (lam : ℝ), lam ≠ 0 →
      betweenScatterClf x y *ᵥ w = lam • withinScatterClf x y *ᵥ w →
      ∃ c : ℝ, w = c • (withinScatterClf x y)⁻¹ *ᵥ (classMeanClf x y 1 - classMeanClf x y 0)) ∧
    ((∀ k, 2 ≤ classCountClf y k) →
      withinScatterClf x y = ((Fintype.card o : ℝ) - 2) • pooledCovClf x y) := by
  set n0 := (classCountClf y 0 : ℝ) with hn0
  set n1 := (classCountClf y 1 : ℝ) with hn1
  set m0 := classMeanClf x y 0
  set m1 := classMeanClf x y 1
  have hN : (Fintype.card o : ℝ) = n0 + n1 := by
    rw [hn0, hn1, ← Nat.cast_add, Fintype.card, card_eq_sum_card_fiberwise (f := y) (t := univ)
      (fun _ _ => mem_univ _), Fin.sum_univ_two]
    rfl
  have hn0p : 0 < n0 := by rw [hn0]; exact_mod_cast Nat.pos_of_ne_zero h0
  have hn1p : 0 < n1 := by rw [hn1]; exact_mod_cast Nat.pos_of_ne_zero h1
  have hsum : ∑ i, x i = n0 • m0 + n1 • m1 := by
    rw [← sum_fiberwise univ y x, Fin.sum_univ_two, sum_class_clf x y h0, sum_class_clf x y h1]
  have hB : betweenScatterClf x y = (n0 * n1 / Fintype.card o) • vecMulVec (m1 - m0) (m1 - m0) := by
    unfold betweenScatterClf
    rw [Fin.sum_univ_two, hsum, hN]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hn0, ← hn1]
    field_simp
    ring
  refine ⟨hB, fun hW w lam hlam hw => ?_, fun h2 => ?_⟩
  · refine ⟨n0 * n1 / Fintype.card o * ((m1 - m0) ⬝ᵥ w) / lam, ?_⟩
    have e : withinScatterClf x y *ᵥ w = lam⁻¹ • betweenScatterClf x y *ᵥ w := by
      rw [hw, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    have hBw : betweenScatterClf x y *ᵥ w =
        (n0 * n1 / Fintype.card o * ((m1 - m0) ⬝ᵥ w)) • (m1 - m0) := by
      rw [hB, smul_mulVec, ← smul_smul]
      congr 1
      ext a
      simp [vecMulVec, mulVec, dotProduct, mul_sum, mul_comm, mul_left_comm]
    conv_lhs => rw [← one_mulVec w, ← nonsing_inv_mul _ hW, ← mulVec_mulVec, e, hBw,
      mulVec_smul, mulVec_smul, smul_smul]
    congr 1
    ring
  · have := withinScatter_eq_clf x y h2
    simpa using this

end FisherClf

section LogisticClf

open Finset Matrix MeasureTheory

/-! ### Logistic regression -/

/-- The function `s ↦ log (1 + e^s)`. -/
noncomputable def softplusClf (s : ℝ) : ℝ := Real.log (1 + Real.exp s)

theorem hasDerivAt_softplus_clf (s : ℝ) : HasDerivAt softplusClf (Real.sigmoid s) s := by
  have h := ((Real.hasDerivAt_exp s).const_add 1).log (by positivity)
  have e : Real.exp s / (1 + Real.exp s) = Real.sigmoid s := by
    rw [Real.sigmoid_def, Real.exp_neg]
    field_simp
    ring
  rw [← e]
  exact h

theorem continuous_softplus_clf : Continuous softplusClf :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_softplus_clf s).continuousAt

theorem strictConvexOn_softplus_clf : StrictConvexOn ℝ Set.univ softplusClf := by
  have hd : deriv softplusClf = Real.sigmoid :=
    funext fun s => (hasDerivAt_softplus_clf s).deriv
  refine StrictMonoOn.strictConvexOn_of_deriv convex_univ continuous_softplus_clf.continuousOn ?_
  rw [hd]
  exact Real.sigmoid_strictMono.strictMonoOn _

theorem softplus_eq_clf (s : ℝ) : softplusClf s = s + softplusClf (-s) := by
  unfold softplusClf
  have h : 1 + Real.exp s = Real.exp s * (1 + Real.exp (-s)) := by
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
  rw [h, Real.log_mul (Real.exp_pos s).ne' (by positivity), Real.log_exp]

theorem max_le_softplus_clf (s : ℝ) : max 0 s ≤ softplusClf s := by
  unfold softplusClf
  refine max_le (Real.log_nonneg (by linarith [Real.exp_pos s])) ?_
  calc s = Real.log (Real.exp s) := (Real.log_exp s).symm
    _ ≤ Real.log (1 + Real.exp s) := Real.log_le_log (Real.exp_pos s) (by linarith)

theorem softplus_lt_clf {s t : ℝ} (h : s < t) : softplusClf s < softplusClf t :=
  Real.log_lt_log (by positivity) (by linarith [Real.exp_lt_exp.2 h])

theorem margin_clf {y : ℝ} (hy : y = 0 ∨ y = 1) (s : ℝ) :
    y * s - softplusClf s = -softplusClf (-((2 * y - 1) * s)) := by
  rcases hy with rfl | rfl
  · have h : -((2 * (0 : ℝ) - 1) * s) = s := by ring
    rw [h]
    ring
  · have h : -((2 * (1 : ℝ) - 1) * s) = -s := by ring
    rw [h, softplus_eq_clf s]
    ring

variable {o q : Type*} [Fintype o] [Fintype q]

/-- The log-likelihood `ℓ(β) = ∑_i (y_i η_i - log (1 + e^{η_i}))` with `η = X β`. -/
noncomputable def logLikClf (X : Matrix o q ℝ) (y : o → ℝ) (β : q → ℝ) : ℝ :=
  ∑ i, (y i * (X *ᵥ β) i - Real.log (1 + Real.exp ((X *ᵥ β) i)))

/-- The logistic regression model: `Y_1, …, Y_n` are independent, with
`P(Y_i = 1) = p_i = σ(x_iᵀ β)`, that is `log (p_i / (1 - p_i)) = x_iᵀ β`, for a coefficient vector
`β ∈ ℝ^q`. The fitted classifier calls `x` class 1 when `σ(xᵀ β̂) > 1/2`, that is when
`xᵀ β̂ > 0`.

In Lean: the rows `x_iᵀ` of `X` are indexed by a finite type `o`, the `Y_i` are real random
variables with values 0 and 1, and `σ` is `Real.sigmoid`. The two "that is" forms are
`logit_sigmoid_clf` and `logisticClf_eq_one_iff`. -/
@[book "def:clf-logistic-model"]
def IsLogisticModelClf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : o → Ω → ℝ)
    (X : Matrix o q ℝ) (β : q → ℝ) : Prop :=
  ProbabilityTheory.iIndepFun Y P ∧ (∀ i ω, Y i ω = 0 ∨ Y i ω = 1) ∧
    ∀ i, P {ω | Y i ω = 1} = ENNReal.ofReal (Real.sigmoid ((X *ᵥ β) i))

/-- The fitted logistic classifier: class 1 when `σ(xᵀ β̂) > 1/2`, else class 0. -/
@[book "def:clf-logistic-model"]
noncomputable def logisticClf (β x : q → ℝ) : Fin 2 :=
  if 1 / 2 < Real.sigmoid (x ⬝ᵥ β) then 1 else 0

theorem logit_sigmoid_clf (t : ℝ) : Real.log (Real.sigmoid t / (1 - Real.sigmoid t)) = t := by
  rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg,
    div_mul_cancel_left₀ (Real.sigmoid_pos t).ne', Real.exp_neg, inv_inv, Real.log_exp]

theorem logisticClf_eq_one_iff (β x : q → ℝ) : logisticClf β x = 1 ↔ 0 < x ⬝ᵥ β := by
  have h : (2⁻¹ : ℝ) < Real.sigmoid (x ⬝ᵥ β) ↔ 0 < x ⬝ᵥ β := by
    rw [← Real.sigmoid_zero, Real.sigmoid_lt_iff]
  by_cases h' : 0 < x ⬝ᵥ β
  · simp [logisticClf, h.2 h', h']
  · simp [logisticClf, mt h.1 h', h']

/-- The probabilities `p_i = σ(x_iᵀ β)`. -/
noncomputable def probVecClf (X : Matrix o q ℝ) (β : q → ℝ) : o → ℝ :=
  fun i => Real.sigmoid ((X *ᵥ β) i)

/-- The weights `p_i (1 - p_i)`. -/
noncomputable def weightClf (X : Matrix o q ℝ) (β : q → ℝ) : o → ℝ :=
  fun i => probVecClf X β i * (1 - probVecClf X β i)

theorem logLik_combo_clf (X : Matrix o q ℝ) (y : o → ℝ) (β β' : q → ℝ) (a b : ℝ) :
    a * logLikClf X y β + b * logLikClf X y β' - logLikClf X y (a • β + b • β') =
      ∑ i, (softplusClf (a * (X *ᵥ β) i + b * (X *ᵥ β') i) -
        (a * softplusClf ((X *ᵥ β) i) + b * softplusClf ((X *ᵥ β') i))) := by
  rw [logLikClf, logLikClf, logLikClf, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold softplusClf
  ring

theorem hess_apply_clf [DecidableEq o] (X : Matrix o q ℝ) (w : o → ℝ) (d : q → ℝ) (j : q) :
    ((Xᵀ * diagonal w * X) *ᵥ d) j = ∑ i, w i * (X *ᵥ d) i * X i j := by
  simp only [← mulVec_mulVec, mulVec_transpose, vecMul, dotProduct, mulVec_diagonal]

theorem line_clf (c a : ℝ) : HasDerivAt (fun t : ℝ => c + t * a) a 0 :=
  (hasDerivAt_mul_const a).const_add c

theorem softplus_line_clf (c a : ℝ) :
    HasDerivAt (fun t : ℝ => softplusClf (c + t * a)) (Real.sigmoid c * a) 0 := by
  exact (hasDerivAt_softplus_clf c).comp_of_eq (0 : ℝ) (line_clf c a) (by simp)

theorem sigmoid_line_clf (c a : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sigmoid (c + t * a))
      (Real.sigmoid c * (1 - Real.sigmoid c) * a) 0 := by
  exact (Real.hasDerivAt_sigmoid c).comp_of_eq (0 : ℝ) (line_clf c a) (by simp)

/-- The log-likelihood is concave: let `p = (p_1, …, p_n)` and `W = diag(p_i (1 - p_i))`. The
gradient and the Hessian of `ℓ` are `∇ℓ(β) = Xᵀ (y - p)` and `∇²ℓ(β) = -Xᵀ W X`. Hence `ℓ` is
concave, and strictly concave when `X` has full column rank.

In Lean: the gradient is the derivative of `t ↦ ℓ(β + t d)` at `0`, which is `∇ℓ(β)ᵀ d`, and the
Hessian is the derivative of `t ↦ ∇ℓ(β + t d)` at `0`, which is `-Xᵀ W X d`, for every direction
`d`. Full column rank is the injectivity of `b ↦ X b`. -/
@[book "prop:clf-concave"]
theorem logLik_concave_clf [DecidableEq o] (X : Matrix o q ℝ) (y : o → ℝ) :
    (∀ β d : q → ℝ, HasDerivAt (fun t : ℝ => logLikClf X y (β + t • d))
      ((Xᵀ *ᵥ (y - probVecClf X β)) ⬝ᵥ d) 0) ∧
    (∀ β d : q → ℝ, HasDerivAt (fun t : ℝ => Xᵀ *ᵥ (y - probVecClf X (β + t • d)))
      (-((Xᵀ * diagonal (weightClf X β) * X) *ᵥ d)) 0) ∧
    ConcaveOn ℝ Set.univ (logLikClf X y) ∧
    (Function.Injective X.mulVec → StrictConcaveOn ℝ Set.univ (logLikClf X y)) := by
  refine ⟨fun β d => ?_, fun β d => ?_, ?_, fun hX => ?_⟩
  · have e : (fun t : ℝ => logLikClf X y (β + t • d)) = fun t => ∑ i,
        (y i * ((X *ᵥ β) i + t * (X *ᵥ d) i) - softplusClf ((X *ᵥ β) i + t * (X *ᵥ d) i)) := by
      funext t
      simp only [logLikClf, softplusClf, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [e]
    have hs : ∀ i ∈ (univ : Finset o), HasDerivAt
        (fun t : ℝ => y i * ((X *ᵥ β) i + t * (X *ᵥ d) i) -
          softplusClf ((X *ᵥ β) i + t * (X *ᵥ d) i))
        (y i * (X *ᵥ d) i - Real.sigmoid ((X *ᵥ β) i) * (X *ᵥ d) i) 0 := fun i _ =>
      ((line_clf _ _).const_mul (y i)).sub (softplus_line_clf _ _)
    refine (HasDerivAt.fun_sum hs).congr_deriv ?_
    rw [mulVec_transpose, ← dotProduct_mulVec]
    simp only [dotProduct, probVecClf, Pi.sub_apply]
    refine sum_congr rfl fun i _ => ?_
    ring
  · rw [hasDerivAt_pi]
    intro j
    have e : (fun t : ℝ => (Xᵀ *ᵥ (y - probVecClf X (β + t • d))) j) = fun t => ∑ i,
        (y i - Real.sigmoid ((X *ᵥ β) i + t * (X *ᵥ d) i)) * X i j := by
      funext t
      simp only [probVecClf, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec_transpose, vecMul, dotProduct, Pi.sub_apply]
    rw [e]
    have hs : ∀ i ∈ (univ : Finset o), HasDerivAt
        (fun t : ℝ => (y i - Real.sigmoid ((X *ᵥ β) i + t * (X *ᵥ d) i)) * X i j)
        ((0 - Real.sigmoid ((X *ᵥ β) i) * (1 - Real.sigmoid ((X *ᵥ β) i)) * (X *ᵥ d) i) *
          X i j) 0 := fun i _ =>
      ((hasDerivAt_const (0 : ℝ) (y i)).sub (sigmoid_line_clf _ _)).mul_const (X i j)
    refine (HasDerivAt.fun_sum hs).congr_deriv ?_
    rw [Pi.neg_apply, hess_apply_clf, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [weightClf, probVecClf]
    ring
  · refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
    have h := logLik_combo_clf X y β β' a b
    have hle : ∑ i, (softplusClf (a * (X *ᵥ β) i + b * (X *ᵥ β') i) -
        (a * softplusClf ((X *ᵥ β) i) + b * softplusClf ((X *ᵥ β') i))) ≤ 0 := by
      refine sum_nonpos fun i _ => ?_
      have := strictConvexOn_softplus_clf.convexOn.2 (Set.mem_univ ((X *ᵥ β) i))
        (Set.mem_univ ((X *ᵥ β') i)) ha hb hab
      simp only [smul_eq_mul] at this
      linarith
    simp only [smul_eq_mul]
    linarith
  · refine ⟨convex_univ, fun β _ β' _ hne a b ha hb hab => ?_⟩
    have h := logLik_combo_clf X y β β' a b
    obtain ⟨i, hi⟩ : ∃ i, (X *ᵥ β) i ≠ (X *ᵥ β') i := by
      by_contra hc
      exact hne (hX (funext fun i => not_not.1 (not_exists.1 hc i)))
    have hlt : ∑ i, (softplusClf (a * (X *ᵥ β) i + b * (X *ᵥ β') i) -
        (a * softplusClf ((X *ᵥ β) i) + b * softplusClf ((X *ᵥ β') i))) < ∑ _i : o, (0 : ℝ) := by
      refine sum_lt_sum (fun i _ => ?_) ⟨i, mem_univ _, ?_⟩
      · have := strictConvexOn_softplus_clf.convexOn.2 (Set.mem_univ ((X *ᵥ β) i))
          (Set.mem_univ ((X *ᵥ β') i)) ha.le hb.le hab
        simp only [smul_eq_mul] at this
        linarith
      · have := strictConvexOn_softplus_clf.2 (Set.mem_univ ((X *ᵥ β) i))
          (Set.mem_univ ((X *ᵥ β') i)) hi ha hb hab
        simp only [smul_eq_mul] at this
        linarith
    rw [sum_const_zero] at hlt
    simp only [smul_eq_mul]
    linarith

/-- The classes are separated if there is a `b ≠ 0` with `x_iᵀ b ≥ 0` for every `y_i = 1` and
`x_iᵀ b ≤ 0` for every `y_i = 0`. -/
def IsSeparatedClf (X : Matrix o q ℝ) (y : o → ℝ) : Prop :=
  ∃ b : q → ℝ, b ≠ 0 ∧ ∀ i, (y i = 1 → 0 ≤ (X *ᵥ b) i) ∧ (y i = 0 → (X *ᵥ b) i ≤ 0)

/-- The sum `∑_i max(0, -s_i x_iᵀ b)` with `s_i = 2 y_i - 1`. -/
noncomputable def sepGapClf (X : Matrix o q ℝ) (y : o → ℝ) (b : q → ℝ) : ℝ :=
  ∑ i, max 0 (-((2 * y i - 1) * (X *ᵥ b) i))

theorem logLik_margin_clf (X : Matrix o q ℝ) {y : o → ℝ} (hy : ∀ i, y i = 0 ∨ y i = 1)
    (β : q → ℝ) :
    logLikClf X y β = -∑ i, softplusClf (-((2 * y i - 1) * (X *ᵥ β) i)) := by
  rw [logLikClf, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => margin_clf (hy i) _

/-- Albert and Anderson: let `X` have full column rank. Call the classes separated if there is
a `b ≠ 0` with `x_iᵀ b ≥ 0` for every `y_i = 1` and `x_iᵀ b ≤ 0` for every `y_i = 0`. The
separation is complete if all these inequalities are strict, and quasi-complete otherwise. The
maximum likelihood estimate `β̂` exists exactly when the classes are not separated, and then it
is unique.

In Lean: full column rank is the injectivity of `b ↦ X b`, the classes `y_i` are the reals 0
and 1, and separation is `IsSeparatedClf`; the names complete and quasi-complete are not
used. -/
@[book "thm:clf-logistic-existence"]
theorem logistic_existence_clf (X : Matrix o q ℝ) (hX : Function.Injective X.mulVec)
    {y : o → ℝ} (hy : ∀ i, y i = 0 ∨ y i = 1) :
    ((∃ β, ∀ β', logLikClf X y β' ≤ logLikClf X y β) ↔ ¬ IsSeparatedClf X y) ∧
    ∀ β β', (∀ b, logLikClf X y b ≤ logLikClf X y β) →
      (∀ b, logLikClf X y b ≤ logLikClf X y β') → β = β' := by
  have hs : ∀ i, 0 ≤ (2 * y i - 1) * (2 * y i - 1) := fun i => mul_self_nonneg _
  have hs1 : ∀ i, (2 * y i - 1) * (2 * y i - 1) = 1 := by
    intro i
    rcases hy i with h | h <;> rw [h] <;> norm_num
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- a separating direction increases `ℓ`
    rintro ⟨β, hβ⟩ ⟨b, hb, hsep⟩
    have hsa : ∀ i, 0 ≤ (2 * y i - 1) * (X *ᵥ b) i := by
      intro i
      rcases hy i with h | h
      · have := (hsep i).2 h
        rw [h]
        linarith
      · have := (hsep i).1 h
        rw [h]
        linarith
    obtain ⟨i, hi⟩ : ∃ i, (X *ᵥ b) i ≠ 0 := by
      by_contra hc
      refine hb (hX ?_)
      rw [mulVec_zero]
      exact funext fun i => not_not.1 (not_exists.1 hc i)
    have hlt : logLikClf X y β < logLikClf X y (β + b) := by
      rw [logLik_margin_clf X hy, logLik_margin_clf X hy, neg_lt_neg_iff]
      refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
      · rcases (hsa j).eq_or_lt with h | h
        · rw [mulVec_add, Pi.add_apply, mul_add, ← h, add_zero]
        · exact (softplus_lt_clf (by rw [mulVec_add, Pi.add_apply]; linarith)).le
      · refine softplus_lt_clf ?_
        rw [mulVec_add, Pi.add_apply]
        have : 0 < (2 * y i - 1) * (X *ᵥ b) i := by
          refine lt_of_le_of_ne (hsa i) (Ne.symm ?_)
          intro h0
          have := congrArg (fun t => (2 * y i - 1) * t) h0
          simp only [← mul_assoc, hs1 i, one_mul, mul_zero] at this
          exact hi this
        linarith
    exact absurd (hβ (β + b)) (not_le.2 hlt)
  · -- not separated: `ℓ` tends to `-∞`, and a maximum exists
    intro hsep
    have hXc : Continuous fun b : q → ℝ => X *ᵥ b := continuous_const.matrix_mulVec continuous_id
    have hη : ∀ i, Continuous fun b : q → ℝ => (X *ᵥ b) i :=
      fun i => (continuous_apply i).comp hXc
    have hGc : Continuous (sepGapClf X y) :=
      continuous_finsetSum _ fun i _ => continuous_const.max ((hη i).const_mul _).neg
    have hG0 : ∀ b, 0 ≤ sepGapClf X y b := fun b => sum_nonneg fun i _ => le_max_left _ _
    have hGpos : ∀ b, b ≠ 0 → 0 < sepGapClf X y b := by
      intro b hb
      refine lt_of_le_of_ne (hG0 b) (Ne.symm fun h0 => hsep ⟨b, hb, fun i => ?_⟩)
      have hi := (sum_eq_zero_iff_of_nonneg fun i _ => le_max_left 0
        (-((2 * y i - 1) * (X *ᵥ b) i))).1 h0 i (mem_univ _)
      have hle : -((2 * y i - 1) * (X *ᵥ b) i) ≤ 0 := by
        rw [← hi]
        exact le_max_right _ _
      constructor
      · intro h
        rw [h] at hle
        linarith
      · intro h
        rw [h] at hle
        linarith
    have hhom : ∀ (r : ℝ) b, 0 ≤ r → sepGapClf X y (r • b) = r * sepGapClf X y b := by
      intro r b hr
      simp only [sepGapClf, mul_sum, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_max_of_nonneg _ _ hr, mul_zero]
      congr 1
      ring
    obtain ⟨g0, hg0, hg⟩ : ∃ g0 : ℝ, 0 < g0 ∧ ∀ b, g0 * ‖b‖ ≤ sepGapClf X y b := by
      rcases (Metric.sphere (0 : q → ℝ) 1).eq_empty_or_nonempty with he | hne
      · refine ⟨1, one_pos, fun b => ?_⟩
        rcases eq_or_ne b 0 with rfl | hb
        · simp [hG0]
        · have : ‖b‖⁻¹ • b ∈ Metric.sphere (0 : q → ℝ) 1 := by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.2 hb)]
          rw [he] at this
          exact absurd this (Set.notMem_empty _)
      · obtain ⟨b0, hb0, hmin⟩ := (isCompact_sphere (0 : q → ℝ) 1).exists_isMinOn hne
          hGc.continuousOn
        have hb0' : b0 ≠ 0 := by
          rintro rfl
          simp at hb0
        refine ⟨sepGapClf X y b0, hGpos b0 hb0', fun b => ?_⟩
        rcases eq_or_ne b 0 with rfl | hb
        · simp [hG0]
        · have hmem : ‖b‖⁻¹ • b ∈ Metric.sphere (0 : q → ℝ) 1 := by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.2 hb)]
          have h1 := hmin hmem
          have h2 : b = ‖b‖ • (‖b‖⁻¹ • b) := by
            rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hb), one_smul]
          rw [h2, hhom _ _ (norm_nonneg _), ← h2, mul_comm]
          exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    have hℓG : ∀ β, logLikClf X y β ≤ -sepGapClf X y β := by
      intro β
      rw [logLik_margin_clf X hy, sepGapClf, neg_le_neg_iff]
      exact sum_le_sum fun i _ => max_le_softplus_clf _
    have hℓc : Continuous (logLikClf X y) := by
      change Continuous fun β => ∑ i, (y i * (X *ᵥ β) i - softplusClf ((X *ᵥ β) i))
      exact continuous_finsetSum _ fun i _ =>
        (continuous_const.mul (hη i)).sub (continuous_softplus_clf.comp (hη i))
    set R := -logLikClf X y 0 / g0 with hR
    have hR0 : 0 ≤ R := div_nonneg (by linarith [hℓG 0, hG0 0]) hg0.le
    have hbound : ∀ β, logLikClf X y 0 ≤ logLikClf X y β → ‖β‖ ≤ R := by
      intro β hβ
      rw [hR, le_div_iff₀ hg0]
      linarith [hg β, hℓG β]
    obtain ⟨βs, hβs, hmax⟩ := (isCompact_closedBall (0 : q → ℝ) R).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hR0⟩ hℓc.continuousOn
    refine ⟨βs, fun β' => ?_⟩
    by_cases hb : β' ∈ Metric.closedBall (0 : q → ℝ) R
    · exact hmax hb
    · have h0 : logLikClf X y 0 ≤ logLikClf X y βs := hmax (Metric.mem_closedBall_self hR0)
      have : logLikClf X y β' < logLikClf X y 0 := by
        by_contra hc
        exact hb (mem_closedBall_zero_iff.2 (hbound β' (not_lt.1 hc)))
      linarith
  · -- uniqueness from strict concavity
    intro β β' hβ hβ'
    classical
    by_contra hne
    have hsc := ((logLik_concave_clf X y).2.2.2 hX).2 (Set.mem_univ β) (Set.mem_univ β') hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have h1 := hβ' β
    have h2 := hβ ((1 / 2 : ℝ) • β + (1 / 2 : ℝ) • β')
    simp only [smul_eq_mul] at hsc
    linarith [hβ β']

end LogisticClf

section IrlsClf

open Finset Matrix MeasureTheory

variable {o q : Type*} [Fintype o] [Fintype q]

/-! ### Newton's method and IRLS -/

/-- The working response `z_i = η_i + (y_i - p_i) / w_i`. -/
noncomputable def workRespClf (X : Matrix o q ℝ) (y : o → ℝ) (β : q → ℝ) : o → ℝ :=
  fun i => (X *ᵥ β) i + (y i - probVecClf X β i) / weightClf X β i

omit [Fintype o] in
theorem weightClf_pos (X : Matrix o q ℝ) (β : q → ℝ) (i : o) : 0 < weightClf X β i :=
  mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _))

/-- Newton's step is a weighted least squares fit: the Newton step
`β⁺ = β - (∇²ℓ(β))⁻¹ ∇ℓ(β)` for the log-likelihood `ℓ` is the unique minimizer of
`∑_i w_i (z_i - x_iᵀ b)²`, that is `β⁺ = (Xᵀ W X)⁻¹ Xᵀ W z`.

In Lean: `X` has full column rank (the injectivity of `b ↦ X b`), `∇ℓ(β) = Xᵀ (y - p)` and
`∇²ℓ(β) = -Xᵀ W X` as in `prop:clf-concave`, the weights are `w_i = p_i (1 - p_i)`, and `z` is
the working response `workRespClf`. -/
@[book "thm:clf-irls-newton"]
theorem irls_newton_clf [DecidableEq o] [DecidableEq q] (X : Matrix o q ℝ)
    (hX : Function.Injective X.mulVec) (y : o → ℝ) (β : q → ℝ) :
    β - (-(Xᵀ * diagonal (weightClf X β) * X))⁻¹ *ᵥ (Xᵀ *ᵥ (y - probVecClf X β)) =
      (Xᵀ * diagonal (weightClf X β) * X)⁻¹ *ᵥ
        (Xᵀ *ᵥ (diagonal (weightClf X β) *ᵥ workRespClf X y β)) ∧
    ∀ b, b ≠ β - (-(Xᵀ * diagonal (weightClf X β) * X))⁻¹ *ᵥ (Xᵀ *ᵥ (y - probVecClf X β)) →
      ∑ i, weightClf X β i * (workRespClf X y β i -
        (X *ᵥ (β - (-(Xᵀ * diagonal (weightClf X β) * X))⁻¹ *ᵥ
          (Xᵀ *ᵥ (y - probVecClf X β)))) i) ^ 2 <
      ∑ i, weightClf X β i * (workRespClf X y β i - (X *ᵥ b) i) ^ 2 := by
  set w := weightClf X β with hw
  set z := workRespClf X y β with hz
  set H := Xᵀ * diagonal w * X with hH
  have hdot : ∀ v u, v ⬝ᵥ Xᵀ *ᵥ u = (X *ᵥ v) ⬝ᵥ u := fun v u => by
    rw [dotProduct_mulVec, vecMul_transpose]
  have hHv : ∀ v, H *ᵥ v = Xᵀ *ᵥ (diagonal w *ᵥ (X *ᵥ v)) := fun v => by
    rw [hH, ← mulVec_mulVec, ← mulVec_mulVec]
  have hquad : ∀ v, v ⬝ᵥ H *ᵥ v = ∑ i, w i * (X *ᵥ v) i ^ 2 := by
    intro v
    rw [hHv, hdot]
    simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun i _ => by ring
  have hpos : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ H *ᵥ v := by
    intro v hv
    obtain ⟨i, hi⟩ : ∃ i, (X *ᵥ v) i ≠ 0 := by
      by_contra hc
      refine hv (hX ?_)
      rw [mulVec_zero]
      exact funext fun i => not_not.1 (not_exists.1 hc i)
    rw [hquad, ← sum_const_zero (s := (univ : Finset o))]
    refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
    · exact mul_nonneg (weightClf_pos X β j).le (sq_nonneg _)
    · exact mul_pos (weightClf_pos X β i) (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hi).symm)
  have hHu : IsUnit H := by
    rw [← mulVec_injective_iff_isUnit]
    intro a b hab
    by_contra hne
    have h0 : H *ᵥ (a - b) = 0 := by
      rw [mulVec_sub]
      exact sub_eq_zero.2 hab
    have := hpos (a - b) (sub_ne_zero.2 hne)
    rw [h0, dotProduct_zero] at this
    exact lt_irrefl _ this
  have hdet : IsUnit H.det := (isUnit_iff_isUnit_det H).1 hHu
  have hneg : (-H)⁻¹ = -H⁻¹ := inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul H hdet])
  have hWz : diagonal w *ᵥ z = diagonal w *ᵥ (X *ᵥ β) + (y - probVecClf X β) := by
    funext i
    have hwi : w i ≠ 0 := (weightClf_pos X β i).ne'
    simp only [mulVec_diagonal, Pi.add_apply, Pi.sub_apply, hz, workRespClf, ← hw]
    rw [mul_add, mul_div_assoc', mul_div_cancel_left₀ _ hwi]
  have hstep : β - (-H)⁻¹ *ᵥ (Xᵀ *ᵥ (y - probVecClf X β)) = H⁻¹ *ᵥ (Xᵀ *ᵥ (diagonal w *ᵥ z)) := by
    rw [hneg, neg_mulVec, sub_neg_eq_add, hWz, mulVec_add, ← hHv, mulVec_add]
    congr 1
    rw [mulVec_mulVec, nonsing_inv_mul H hdet, one_mulVec]
  refine ⟨hstep, fun b hb => ?_⟩
  rw [hstep] at hb ⊢
  set βn := H⁻¹ *ᵥ (Xᵀ *ᵥ (diagonal w *ᵥ z)) with hβn
  have hnormal : H *ᵥ βn = Xᵀ *ᵥ (diagonal w *ᵥ z) := by
    rw [hβn, mulVec_mulVec, mul_nonsing_inv H hdet, one_mulVec]
  set d := b - βn with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hb
  have hcross : ∑ i, w i * (z i - (X *ᵥ βn) i) * (X *ᵥ d) i = 0 := by
    have h1 : Xᵀ *ᵥ (diagonal w *ᵥ (z - X *ᵥ βn)) = 0 := by
      rw [mulVec_sub, mulVec_sub, ← hHv, hnormal, sub_self]
    have h2 : (X *ᵥ d) ⬝ᵥ (diagonal w *ᵥ (z - X *ᵥ βn)) = 0 := by
      rw [← hdot, h1, dotProduct_zero]
    rw [← h2]
    simp only [dotProduct, mulVec_diagonal, Pi.sub_apply]
    exact sum_congr rfl fun i _ => by ring
  have hXb : X *ᵥ b = X *ᵥ βn + X *ᵥ d := by rw [← mulVec_add, hd, add_sub_cancel]
  have key : ∑ i, w i * (z i - (X *ᵥ b) i) ^ 2 = ∑ i, w i * (z i - (X *ᵥ βn) i) ^ 2 -
      2 * ∑ i, w i * (z i - (X *ᵥ βn) i) * (X *ᵥ d) i + ∑ i, w i * (X *ᵥ d) i ^ 2 := by
    rw [hXb, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    ring
  rw [key, hcross, ← hquad]
  linarith [hpos d hd0]

end IrlsClf

section FirstStepClf

open Finset Matrix

/-! ### The first step of IRLS -/

/-- The design matrix `[1, x]` with a leading column of ones. -/
def designClf {o n : Type*} (x : o → n → ℝ) : Matrix o (Option n) ℝ :=
  Matrix.of fun i j => j.elim 1 (x i)

/-- The responses `y_i ∈ {0, 1}` of the classes. -/
def respClf {o : Type*} (y : o → Fin 2) : o → ℝ := fun i => if y i = 1 then 1 else 0

/-- The total scatter matrix `S = ∑_i (x_i - x̄)(x_i - x̄)ᵀ`. -/
noncomputable def scatterClf {o n : Type*} [Fintype o] (x : o → n → ℝ) : Matrix n n ℝ :=
  ∑ i, vecMulVec (x i - (Fintype.card o : ℝ)⁻¹ • ∑ i, x i)
    (x i - (Fintype.card o : ℝ)⁻¹ • ∑ i, x i)

theorem sum_center_clf {o n : Type*} [Fintype o] [Nonempty o] (x : o → n → ℝ) :
    ∑ i, (x i - (Fintype.card o : ℝ)⁻¹ • ∑ i, x i) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero), sub_self]

/-- The total scatter splits as `S = S_W + B`. -/
theorem total_scatter_clf {o n ι : Type*} [Fintype o] [Fintype ι] [DecidableEq ι]
    (x : o → n → ℝ) (y : o → ι) :
    scatterClf x = withinScatterClf x y + betweenScatterClf x y := by
  set xb := (Fintype.card o : ℝ)⁻¹ • ∑ i, x i with hxb
  have hE : ∀ k a, ∑ i with y i = k, (x i - classMeanClf x y k) a = 0 := by
    intro k a
    by_cases hk : classCountClf y k = 0
    · rw [card_eq_zero.1 hk, sum_empty]
    · have h : ∑ i with y i = k, (x i - classMeanClf x y k) = 0 := by
        rw [sum_sub_distrib, sum_class_clf x y hk, sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
        exact sub_self _
      rw [← Finset.sum_apply, h, Pi.zero_apply]
  ext a b
  simp only [scatterClf, withinScatterClf, betweenScatterClf, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, ← hxb]
  rw [← sum_fiberwise univ y (fun i => (x i - xb) a * (x i - xb) b), ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hsplit : ∀ i, x i - xb = (x i - classMeanClf x y k) + (classMeanClf x y k - xb) :=
    fun i => (sub_add_sub_cancel _ _ _).symm
  have hc : ((univ.filter fun i => y i = k).card : ℝ) = classCountClf y k := rfl
  simp only [hsplit, Pi.add_apply, add_mul, mul_add, sum_add_distrib, ← sum_mul, ← mul_sum,
    hE, sum_const, nsmul_eq_mul, hc]
  ring

/-- The slopes of a least squares fit with an intercept solve `S γ = ∑_i r_i (x_i - x̄)`. -/
theorem normal_slopes_clf {o n : Type*} [Fintype o] [Fintype n] [Nonempty o] (x : o → n → ℝ)
    (s : Option n → ℝ) (r : o → ℝ)
    (h : (designClf x)ᵀ *ᵥ (designClf x *ᵥ s) = (designClf x)ᵀ *ᵥ r) :
    scatterClf x *ᵥ (fun j => s (some j)) =
      ∑ i, r i • (x i - (Fintype.card o : ℝ)⁻¹ • ∑ i, x i) ∧
    ∑ i, (s none + x i ⬝ᵥ fun j => s (some j)) = ∑ i, r i := by
  set xb := (Fintype.card o : ℝ)⁻¹ • ∑ i, x i with hxb
  set γ : n → ℝ := fun j => s (some j) with hγ
  have hXt0 : ∀ u, ((designClf x)ᵀ *ᵥ u) none = ∑ i, u i := fun u => by
    simp [designClf, mulVec, dotProduct]
  have hXt : ∀ u j, ((designClf x)ᵀ *ᵥ u) (some j) = ∑ i, x i j * u i := fun u j => by
    simp [designClf, mulVec, dotProduct]
  have hX : ∀ i, (designClf x *ᵥ s) i = s none + x i ⬝ᵥ γ := fun i => by
    simp [designClf, mulVec, dotProduct, Fintype.sum_option, hγ]
  have h0 : ∑ i, (s none + x i ⬝ᵥ γ) = ∑ i, r i := by
    have := congrFun h none
    rw [hXt0, hXt0] at this
    simpa only [hX] using this
  refine ⟨?_, h0⟩
  have hc : ∀ j, ∑ i, (x i - xb) j = 0 := fun j => by
    rw [← Finset.sum_apply, sum_center_clf, Pi.zero_apply]
  funext j
  have hj := congrFun h (some j)
  rw [hXt, hXt] at hj
  simp only [hX] at hj
  simp only [scatterClf, ← hxb, Matrix.sum_mulVec, vecMulVec_mulVec, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  have e1 : ∀ i, MulOpposite.op ((x i - xb) ⬝ᵥ γ) • (x i - xb) j =
      (x i - xb) j * (s none + x i ⬝ᵥ γ) - (x i - xb) j * (s none + xb ⬝ᵥ γ) := by
    intro i
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, sub_dotProduct]
    ring
  rw [sum_congr rfl fun i _ => e1 i, sum_sub_distrib, ← sum_mul, hc, zero_mul, sub_zero]
  have e2 : ∑ i, (x i - xb) j * (s none + x i ⬝ᵥ γ) =
      ∑ i, x i j * (s none + x i ⬝ᵥ γ) - xb j * ∑ i, (s none + x i ⬝ᵥ γ) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
  rw [e2, hj, h0, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring

/-- The first IRLS step points along LDA: let there be two classes with means `μ̂_0 ≠ μ̂_1`, and
let the within-class matrix `S_W` be positive definite. Then the slopes of the first IRLS step
from `β = 0`, with `λ = 0`, are `c S_W⁻¹ (μ̂_1 - μ̂_0)` for a number `c > 0`.

In Lean: the measurements `x_i` have no leading 1, the design matrix is `[1, x]`
(`designClf`), and its columns are indexed by `Option n`, with `none` for the intercept and
`some j` for the slope of the measurement `j`. The responses are `1` for class 1 and `0` for
class 0, and both classes have points. The first step is the Newton step
`0 - (∇²ℓ(0))⁻¹ ∇ℓ(0)`, with `∇ℓ(β) = Xᵀ (y - p)` and `∇²ℓ(β) = -Xᵀ W X` as in
`thm:clf-irls-newton`. The assumption `μ̂_0 ≠ μ̂_1` is not needed: without it both sides are
`0`. -/
@[book "prop:clf-first-step"]
theorem first_step_clf {o n : Type*} [Fintype o] [DecidableEq o] [Fintype n] [DecidableEq n]
    (x : o → n → ℝ) (y : o → Fin 2) (h0 : classCountClf y 0 ≠ 0)
    (h1 : classCountClf y 1 ≠ 0) (hSW : (withinScatterClf x y).PosDef) :
    ∃ c : ℝ, 0 < c ∧ (fun j => (0 - (-((designClf x)ᵀ *
      diagonal (weightClf (designClf x) 0) * designClf x))⁻¹ *ᵥ ((designClf x)ᵀ *ᵥ
        (respClf y - probVecClf (designClf x) 0))) (some j)) =
      c • (withinScatterClf x y)⁻¹ *ᵥ (classMeanClf x y 1 - classMeanClf x y 0) := by
  obtain ⟨i0, -⟩ := card_ne_zero.1 h1
  have : Nonempty o := ⟨i0⟩
  set X := designClf x with hX
  set SW := withinScatterClf x y with hSWd
  set d := classMeanClf x y 1 - classMeanClf x y 0 with hd
  set xb := (Fintype.card o : ℝ)⁻¹ • ∑ i, x i with hxb
  set N := (Fintype.card o : ℝ) with hNd
  set n0 := (classCountClf y 0 : ℝ) with hn0
  set n1 := (classCountClf y 1 : ℝ) with hn1
  set m := n0 * n1 / N with hm
  have hN : N = n0 + n1 := by
    rw [hNd, hn0, hn1, ← Nat.cast_add, Fintype.card, card_eq_sum_card_fiberwise (f := y)
      (t := univ) (fun _ _ => mem_univ _), Fin.sum_univ_two]
    rfl
  have hn0p : 0 < n0 := Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
  have hn1p : 0 < n1 := Nat.cast_pos.2 (Nat.pos_of_ne_zero h1)
  have hmp : 0 < m := by rw [hm, hN]; positivity
  have hS : scatterClf x = SW + m • vecMulVec d d := by
    rw [total_scatter_clf x y, (fisher_lda_clf x y h0 h1).1]
  have hSv : ∀ v, scatterClf x *ᵥ v = SW *ᵥ v + (m * (d ⬝ᵥ v)) • d := by
    intro v
    rw [hS, add_mulVec]
    congr 1
    funext j
    simp only [mulVec, dotProduct, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      Pi.smul_apply]
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun k _ => by ring
  have hpos : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ scatterClf x *ᵥ v := by
    intro v hv
    rw [hSv, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h1' := hSW.dotProduct_mulVec_pos hv
    rw [star_trivial] at h1'
    have h2' : 0 ≤ m * (d ⬝ᵥ v) * (v ⬝ᵥ d) := by
      rw [dotProduct_comm v d, mul_assoc]
      exact mul_nonneg hmp.le (mul_self_nonneg _)
    linarith
  have hinj : ∀ v, scatterClf x *ᵥ v = 0 → v = 0 := by
    intro v hv
    by_contra h
    have := hpos v h
    rw [hv, dotProduct_zero] at this
    exact lt_irrefl _ this
  have hp : probVecClf X 0 = fun _ => 2⁻¹ := funext fun i => by
    simp [probVecClf, Real.sigmoid_zero]
  have hw : weightClf X 0 = fun _ => 4⁻¹ := funext fun i => by
    simp only [weightClf, hp]
    norm_num
  set H := Xᵀ * diagonal (weightClf X 0) * X with hH
  have hHv : ∀ v, H *ᵥ v = (4⁻¹ : ℝ) • (Xᵀ *ᵥ (X *ᵥ v)) := by
    intro v
    rw [hH, ← mulVec_mulVec, ← mulVec_mulVec, hw, ← mulVec_smul]
    congr 1
    funext i
    simp [mulVec_diagonal]
  have hHinj : ∀ v, H *ᵥ v = 0 → v = 0 := by
    intro v hv
    rw [hHv, smul_eq_zero] at hv
    have hv' : Xᵀ *ᵥ (X *ᵥ v) = Xᵀ *ᵥ (0 : o → ℝ) := by
      rw [mulVec_zero]
      exact hv.resolve_left (by norm_num)
    obtain ⟨h1', h2'⟩ := normal_slopes_clf x v 0 hv'
    simp only [Pi.zero_apply, zero_smul, sum_const_zero] at h1' h2'
    have hγ : (fun j => v (some j)) = 0 := hinj _ h1'
    rw [hγ] at h2'
    simp only [dotProduct_zero, add_zero, sum_const, card_univ, nsmul_eq_mul] at h2'
    have hnone : v none = 0 := (mul_eq_zero.1 h2').resolve_left
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    funext j
    cases j with
    | none => exact hnone
    | some j => exact congrFun hγ j
  have hHu : IsUnit H.det := by
    rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
    intro a b hab
    exact sub_eq_zero.1 (hHinj (a - b) (by rw [mulVec_sub, hab, sub_self]))
  set g := Xᵀ *ᵥ (respClf y - probVecClf X 0) with hgd
  set r : o → ℝ := fun i => 4 * respClf y i - 2 with hr
  have hg : g = (4⁻¹ : ℝ) • (Xᵀ *ᵥ r) := by
    rw [hgd, ← mulVec_smul]
    congr 1
    funext i
    simp only [hr, hp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hneg : (-H)⁻¹ = -H⁻¹ := inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul H hHu])
  have hstep : 0 - (-H)⁻¹ *ᵥ g = H⁻¹ *ᵥ g := by rw [hneg, neg_mulVec, zero_sub, neg_neg]
  set s := H⁻¹ *ᵥ g with hsd
  have hs : Xᵀ *ᵥ (X *ᵥ s) = Xᵀ *ᵥ r := by
    have : H *ᵥ s = g := by rw [hsd, mulVec_mulVec, mul_nonsing_inv H hHu, one_mulVec]
    rw [hHv, hg] at this
    exact (smul_right_inj (by norm_num : (4⁻¹ : ℝ) ≠ 0)).1 this
  obtain ⟨hS1, -⟩ := normal_slopes_clf x s r hs
  have hfib : ∀ f : o → ℝ, ∑ i, f i = ∑ i with y i = 0, f i + ∑ i with y i = 1, f i :=
    fun f => by rw [← sum_fiberwise univ y f, Fin.sum_univ_two]
  have hR : ∑ i, r i • (x i - xb) = (4 * m) • d := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    obtain ⟨S0, hS0⟩ : ∃ S, ∑ i with y i = 0, x i j = S := ⟨_, rfl⟩
    obtain ⟨S1, hS1⟩ : ∃ S, ∑ i with y i = 1, x i j = S := ⟨_, rfl⟩
    have hxbj : xb j = N⁻¹ * (S0 + S1) := by
      rw [hxb, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hfib, hS0, hS1]
    have hμ0 : classMeanClf x y 0 j = n0⁻¹ * S0 := by
      rw [classMeanClf, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hS0]
    have hμ1 : classMeanClf x y 1 j = n1⁻¹ * S1 := by
      rw [classMeanClf, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hS1]
    have hr0 : ∀ i ∈ univ.filter (fun i => y i = 0), r i * (x i j - xb j) =
        -2 * x i j + 2 * xb j := by
      intro i hi
      rw [mem_filter] at hi
      rw [show r i = -2 by simp [hr, respClf, hi.2]]
      ring
    have hr1 : ∀ i ∈ univ.filter (fun i => y i = 1), r i * (x i j - xb j) =
        2 * x i j + -2 * xb j := by
      intro i hi
      rw [mem_filter] at hi
      rw [show r i = 2 by simp [hr, respClf, hi.2]; norm_num]
      ring
    have hc : ∀ k, ((univ.filter fun i => y i = k).card : ℝ) = classCountClf y k :=
      fun k => rfl
    have s0 : ∑ i with y i = 0, r i * (x i j - xb j) = -2 * S0 + n0 * (2 * xb j) := by
      rw [sum_congr rfl hr0, sum_add_distrib, sum_const, nsmul_eq_mul, hc, ← mul_sum, hS0]
    have s1 : ∑ i with y i = 1, r i * (x i j - xb j) = 2 * S1 + n1 * (-2 * xb j) := by
      rw [sum_congr rfl hr1, sum_add_distrib, sum_const, nsmul_eq_mul, hc, ← mul_sum, hS1]
    have hdj : d j = n1⁻¹ * S1 - n0⁻¹ * S0 := by rw [hd, Pi.sub_apply, hμ0, hμ1]
    rw [hfib, s0, s1, hdj, hxbj, hm, hN]
    field_simp
    ring
  set v := SW⁻¹ *ᵥ d with hv
  have hSWu : IsUnit SW.det := (isUnit_iff_isUnit_det SW).1 hSW.isUnit
  have hSWv : SW *ᵥ v = d := by rw [hv, mulVec_mulVec, mul_nonsing_inv SW hSWu, one_mulVec]
  have ha : 0 ≤ d ⬝ᵥ v := by
    rw [← hSWv, dotProduct_comm]
    by_cases hv0 : v = 0
    · rw [hv0, zero_dotProduct]
    · have := hSW.dotProduct_mulVec_pos hv0
      rw [star_trivial] at this
      exact this.le
  have hden : 0 < 1 + m * (d ⬝ᵥ v) := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hmp.le ha)
  refine ⟨4 * m / (1 + m * (d ⬝ᵥ v)), div_pos (by positivity) hden, ?_⟩
  rw [hstep]
  rw [← sub_eq_zero]
  apply hinj
  rw [mulVec_sub, hS1, hR, mulVec_smul, hSv, hSWv]
  funext j
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply]
  field_simp
  ring

end FirstStepClf

section SoftmaxClf

open Finset Matrix MeasureTheory

variable {o q : Type*} [Fintype o] [Fintype q]

/-! ### Many classes -/

theorem exp_line_clf (c a : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (c + t * a)) (Real.exp c * a) 0 := by
  exact (Real.hasDerivAt_exp c).comp_of_eq (0 : ℝ) (line_clf c a) (by simp)

/-- The softmax function: `softmax(η)_k = e^{η_k} / ∑_l e^{η_l}`. -/
@[book "def:clf-softmax"]
noncomputable def softmaxClf {ι : Type*} [Fintype ι] (η : ι → ℝ) (k : ι) : ℝ :=
  Real.exp (η k) / ∑ l, Real.exp (η l)

/-- The softmax function and the multinomial logistic model: the **softmax function** maps
`η ∈ ℝ^K` to the probability vector with entries `softmax(η)_k = e^{η_k} / ∑_l e^{η_l}`. The
**multinomial logistic model** for classes `y_i ∈ {1, …, K}` has coefficient vectors
`β_1, …, β_K ∈ ℝ^q`, and says that the `Y_i` are independent with
`P(Y_i = k) = p_{ik} = softmax(η_i)_k`, where `η_{ik} = x_iᵀ β_k`.

In Lean: the classes form a finite type `ι` and the rows `x_iᵀ` of `X` are indexed by `o`. -/
@[book "def:clf-softmax"]
def IsMultinomialModelClf {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι]
    (P : Measure Ω) (Y : o → Ω → ι) (X : Matrix o q ℝ) (β : ι → q → ℝ) : Prop :=
  ProbabilityTheory.iIndepFun Y P ∧
    ∀ i k, P {ω | Y i ω = k} = ENNReal.ofReal (softmaxClf (fun l => (X *ᵥ β l) i) k)

/-- The multinomial log-likelihood `ℓ(β) = ∑_i (η_{i y_i} - log ∑_l e^{η_{il}})`. -/
noncomputable def multLogLikClf {ι : Type*} [Fintype ι] (X : Matrix o q ℝ) (y : o → ι)
    (β : ι → q → ℝ) : ℝ :=
  ∑ i, ((X *ᵥ β (y i)) i - Real.log (∑ l, Real.exp ((X *ᵥ β l) i)))

/-- The gradient `∑_i (1{y_i = k} - p_{ik}) x_i` of `ℓ` in `β_k`. -/
noncomputable def multGradClf {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix o q ℝ)
    (y : o → ι) (β : ι → q → ℝ) (k : ι) : q → ℝ :=
  ∑ i, ((if y i = k then 1 else 0) - softmaxClf (fun l => (X *ᵥ β l) i) k) • X i

/-- The block `(k, l)` of the Hessian, `-∑_i p_{ik} (δ_{kl} - p_{il}) x_i x_iᵀ`. -/
noncomputable def multHessClf {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix o q ℝ)
    (β : ι → q → ℝ) (k l : ι) : Matrix q q ℝ :=
  -∑ i, (softmaxClf (fun m => (X *ᵥ β m) i) k *
    ((if k = l then 1 else 0) - softmaxClf (fun m => (X *ᵥ β m) i) l)) • vecMulVec (X i) (X i)

theorem softmax_sum_clf {ι : Type*} [Fintype ι] [Nonempty ι] (η : ι → ℝ) :
    ∑ k, softmaxClf η k = 1 := by
  have h : 0 < ∑ l, Real.exp (η l) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  simp only [softmaxClf]
  rw [← sum_div, div_self h.ne']

theorem softmax_pos_clf {ι : Type*} [Fintype ι] [Nonempty ι] (η : ι → ℝ) (k : ι) :
    0 < softmaxClf η k :=
  div_pos (Real.exp_pos _) (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)

/-- The log-sum-exp function is convex. -/
theorem lse_convex_clf {ι : Type*} [Fintype ι] [Nonempty ι] (u v : ι → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.log (∑ l, Real.exp (a * u l + b * v l)) ≤
      a * Real.log (∑ l, Real.exp (u l)) + b * Real.log (∑ l, Real.exp (v l)) := by
  set S := ∑ l, Real.exp (u l) with hS
  set T := ∑ l, Real.exp (v l) with hT
  have hS0 : 0 < S := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hT0 : 0 < T := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have key : ∑ l, Real.exp (a * u l + b * v l) ≤ S ^ a * T ^ b := by
    have hterm : ∀ l, Real.exp (a * u l + b * v l) ≤
        (a * (Real.exp (u l) / S) + b * (Real.exp (v l) / T)) * (S ^ a * T ^ b) := by
      intro l
      have hg := Real.geom_mean_le_arith_mean2_weighted ha hb (div_pos (Real.exp_pos (u l)) hS0).le
        (div_pos (Real.exp_pos (v l)) hT0).le hab
      have e : Real.exp (a * u l + b * v l) =
          (Real.exp (u l) / S) ^ a * (Real.exp (v l) / T) ^ b * (S ^ a * T ^ b) := by
        rw [Real.div_rpow (Real.exp_pos _).le hS0.le, Real.div_rpow (Real.exp_pos _).le hT0.le,
          ← Real.exp_mul, ← Real.exp_mul, Real.exp_add]
        have h1 : S ^ a ≠ 0 := (Real.rpow_pos_of_pos hS0 a).ne'
        have h2 : T ^ b ≠ 0 := (Real.rpow_pos_of_pos hT0 b).ne'
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right hg (by positivity)
    calc ∑ l, Real.exp (a * u l + b * v l)
        ≤ ∑ l, (a * (Real.exp (u l) / S) + b * (Real.exp (v l) / T)) * (S ^ a * T ^ b) :=
          sum_le_sum fun l _ => hterm l
      _ = (a * (S / S) + b * (T / T)) * (S ^ a * T ^ b) := by
          rw [← sum_mul, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_div]
      _ = S ^ a * T ^ b := by rw [div_self hS0.ne', div_self hT0.ne', mul_one, mul_one, hab,
          one_mul]
  calc Real.log (∑ l, Real.exp (a * u l + b * v l)) ≤ Real.log (S ^ a * T ^ b) :=
        Real.log_le_log (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty) key
    _ = a * Real.log S + b * Real.log T := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hS0 a).ne' (Real.rpow_pos_of_pos hT0 b).ne',
          Real.log_rpow hS0, Real.log_rpow hT0]

theorem var_form_clf {ι : Type*} [Fintype ι] [DecidableEq ι] (p c : ι → ℝ)
    (hp1 : ∑ k, p k = 1) :
    ∑ l, ∑ k, p k * ((if k = l then 1 else 0) - p l) * (c k * c l) =
      ∑ k, p k * (c k - ∑ j, p j * c j) ^ 2 := by
  have h : ∀ l k, p k * ((if k = l then 1 else 0) - p l) * (c k * c l) =
      (if k = l then p k * c k ^ 2 else 0) - (p l * c l) * (p k * c k) := by
    intro l k
    split_ifs with hkl
    · subst hkl
      ring
    · ring
  simp only [h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [← sum_mul_sum]
  obtain ⟨m, hm⟩ : ∃ m, ∑ j, p j * c j = m := ⟨_, rfl⟩
  rw [hm]
  have h2 : ∑ k, p k * (c k - m) ^ 2 =
      ∑ k, p k * c k ^ 2 - 2 * m * ∑ k, p k * c k + m ^ 2 * ∑ k, p k := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [h2, hp1, hm]
  ring

/-- The Hessian of the multinomial log-likelihood: the gradient of `ℓ` in `β_k` is
`∑_i (1{y_i = k} - p_{ik}) x_i`. The block `(k, l)` of the Hessian is
`∂²ℓ / ∂β_k ∂β_lᵀ = -∑_i p_{ik} (δ_{kl} - p_{il}) x_i x_iᵀ`. The Hessian is negative
semidefinite, so `ℓ` is concave.

In Lean: the gradient is the derivative of `t ↦ ℓ(β + t D)` at `0`, which is `∑_k ∇_kᵀ D_k`, for
every direction `D = (D_1, …, D_K)`. The Hessian is given by its blocks `multHessClf`, whose
quadratic form is shown to be at most `0`; that these blocks are the second derivatives of `ℓ`
is left out. The concavity of `ℓ` is proved directly from the convexity of `log ∑_l e^{η_l}`. -/
@[book "prop:clf-softmax-hessian"]
theorem softmax_hessian_clf {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (X : Matrix o q ℝ) (y : o → ι) :
    (∀ β D : ι → q → ℝ, HasDerivAt (fun t : ℝ => multLogLikClf X y (β + t • D))
      (∑ k, multGradClf X y β k ⬝ᵥ D k) 0) ∧
    (∀ β D : ι → q → ℝ, ∑ k, ∑ l, D k ⬝ᵥ multHessClf X β k l *ᵥ D l ≤ 0) ∧
    ConcaveOn ℝ Set.univ (multLogLikClf X y) := by
  refine ⟨fun β D => ?_, fun β D => ?_, ?_⟩
  · have e : (fun t : ℝ => multLogLikClf X y (β + t • D)) = fun t => ∑ i,
        (((X *ᵥ β (y i)) i + t * (X *ᵥ D (y i)) i) -
          Real.log (∑ l, Real.exp ((X *ᵥ β l) i + t * (X *ᵥ D l) i))) := by
      funext t
      simp only [multLogLikClf, Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul,
        smul_eq_mul]
    rw [e]
    have hl : ∀ i, HasDerivAt
        (fun t : ℝ => Real.log (∑ l, Real.exp ((X *ᵥ β l) i + t * (X *ᵥ D l) i)))
        ((∑ l, Real.exp ((X *ᵥ β l) i) * (X *ᵥ D l) i) / ∑ l, Real.exp ((X *ᵥ β l) i)) 0 := by
      intro i
      have he : ∀ l ∈ (univ : Finset ι), HasDerivAt
          (fun t : ℝ => Real.exp ((X *ᵥ β l) i + t * (X *ᵥ D l) i))
          (Real.exp ((X *ᵥ β l) i) * (X *ᵥ D l) i) 0 := fun l _ => exp_line_clf _ _
      have hS : (∑ l, Real.exp ((X *ᵥ β l) i + 0 * (X *ᵥ D l) i)) ≠ 0 :=
        (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'
      have h := (HasDerivAt.fun_sum he).log hS
      simp only [zero_mul, add_zero] at h
      exact h
    have hs : ∀ i ∈ (univ : Finset o), HasDerivAt
        (fun t : ℝ => ((X *ᵥ β (y i)) i + t * (X *ᵥ D (y i)) i) -
          Real.log (∑ l, Real.exp ((X *ᵥ β l) i + t * (X *ᵥ D l) i)))
        ((X *ᵥ D (y i)) i -
          (∑ l, Real.exp ((X *ᵥ β l) i) * (X *ᵥ D l) i) / ∑ l, Real.exp ((X *ᵥ β l) i)) 0 :=
      fun i _ => (line_clf _ _).sub (hl i)
    refine (HasDerivAt.fun_sum hs).congr_deriv ?_
    simp only [multGradClf, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have hrow : ∀ l, X i ⬝ᵥ D l = (X *ᵥ D l) i := fun l => rfl
    simp only [hrow, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq,
      mem_univ, ite_true, softmaxClf, div_mul_eq_mul_div, ← sum_div]
  · -- the quadratic form is `-∑_i (∑_k p_k c_k² - (∑_k p_k c_k)²)`
    set p : o → ι → ℝ := fun i k => softmaxClf (fun m => (X *ᵥ β m) i) k with hp
    set c : o → ι → ℝ := fun i k => (X *ᵥ D k) i with hc
    have hform : ∀ k l, D k ⬝ᵥ multHessClf X β k l *ᵥ D l =
        -∑ i, p i k * ((if k = l then 1 else 0) - p i l) * (c i k * c i l) := by
      intro k l
      simp only [multHessClf, neg_mulVec, dotProduct_neg, sum_mulVec, smul_mulVec,
        dotProduct_sum, dotProduct_smul, smul_eq_mul]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      have : D k ⬝ᵥ vecMulVec (X i) (X i) *ᵥ D l = c i k * c i l := by
        simp only [hc, vecMulVec_mulVec, dotProduct_smul]
        rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, dotProduct_comm (D k)]
        rfl
      rw [this]
    set G : o → ι → ι → ℝ := fun i k l =>
      p i k * ((if k = l then 1 else 0) - p i l) * (c i k * c i l) with hG
    have hswap : ∑ k, ∑ l, ∑ i, G i k l = ∑ i, ∑ l, ∑ k, G i k l := by
      calc ∑ k, ∑ l, ∑ i, G i k l = ∑ k, ∑ i, ∑ l, G i k l := sum_congr rfl fun k _ => sum_comm
        _ = ∑ i, ∑ k, ∑ l, G i k l := sum_comm
        _ = ∑ i, ∑ l, ∑ k, G i k l := sum_congr rfl fun i _ => sum_comm
    simp only [hform, sum_neg_distrib, neg_nonpos]
    rw [hswap]
    refine sum_nonneg fun i _ => ?_
    change 0 ≤ ∑ l, ∑ k, p i k * ((if k = l then 1 else 0) - p i l) * (c i k * c i l)
    rw [var_form_clf (p i) (c i) (softmax_sum_clf _)]
    exact sum_nonneg fun k _ => mul_nonneg (softmax_pos_clf _ k).le (sq_nonneg _)
  · refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, multLogLikClf, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h := lse_convex_clf (fun l => (X *ᵥ β l) i) (fun l => (X *ᵥ β' l) i) ha hb hab
    simp only [Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul, smul_eq_mul]
    linarith

end SoftmaxClf

section KnnRocClf

open Finset

/-! ### Nearest neighbours -/

section Knn

variable {o ι : Type*} [Fintype o] [LinearOrder o] {p : ℕ}

/-- The sort key of the training point `i` for the new point `z`: the distance, then the index. -/
noncomputable def knnKeyClf (x : o → EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin p))
    (i : o) : ℝ ×ₗ o :=
  toLex (dist (x i) z, i)

/-- The `k` nearest neighbours `N_k(z)`: the points with fewer than `k` points before them in
the order by distance to `z`, ties broken by the index. -/
noncomputable def knnNbrsClf (x : o → EuclideanSpace ℝ (Fin p)) (k : ℕ)
    (z : EuclideanSpace ℝ (Fin p)) : Finset o :=
  univ.filter fun i => (univ.filter fun j => knnKeyClf x z j < knnKeyClf x z i).card < k

/-- The number of votes for the class `c` among the `k` nearest neighbours. -/
noncomputable def knnVotesClf [DecidableEq ι] (x : o → EuclideanSpace ℝ (Fin p)) (y : o → ι)
    (k : ℕ) (z : EuclideanSpace ℝ (Fin p)) (c : ι) : ℕ :=
  ((knnNbrsClf x k z).filter fun i => y i = c).card

/-- The k-nearest neighbour classifier: let `x_1, …, x_n` be training points with classes
`y_1, …, y_n`, and let `1 ≤ k ≤ n`. For a new point `x`, order the training points by their
Euclidean distance to `x`, with ties broken by the index, and let `N_k(x)` be the first `k`.
The k-nearest neighbour classifier (k-NN) assigns to `x` the class that occurs most often in
`N_k(x)`. A tie in this vote goes to the tied class with the nearest point in `N_k(x)`.

In Lean: the indices form a finite linear order `o`, the classes a finite type `ι`, and the
points lie in `EuclideanSpace ℝ (Fin p)`. The neighbours whose class has the most votes are
collected, and the class of the first of them in the order by distance is returned. When there
is no neighbour (`k = 0` or `n = 0`) the classifier returns the default class. -/
@[book "def:clf-knn"]
noncomputable def knnClf [Fintype ι] [DecidableEq ι] [Inhabited ι]
    (x : o → EuclideanSpace ℝ (Fin p)) (y : o → ι) (k : ℕ) (z : EuclideanSpace ℝ (Fin p)) : ι :=
  if h : ((knnNbrsClf x k z).filter fun i =>
      ∀ c, knnVotesClf x y k z c ≤ knnVotesClf x y k z (y i)).Nonempty then
    y (ofLex ((((knnNbrsClf x k z).filter fun i =>
      ∀ c, knnVotesClf x y k z c ≤ knnVotesClf x y k z (y i)).image (knnKeyClf x z)).min'
        (h.image _))).2
  else default

end Knn

/-! ### ROC curves -/

section Roc

variable {o : Type*} [Fintype o]

/-- The number `n_k` of points of class `k`. -/
noncomputable def rocNClf (y : o → Fin 2) (k : Fin 2) : ℝ :=
  ((univ.filter fun i => y i = k).card : ℝ)

/-- The false positive rate `F(c) = #{i : y_i = 0, s_i > c} / n_0`. -/
@[book "def:clf-roc"]
noncomputable def rocFClf (s : o → ℝ) (y : o → Fin 2) (c : ℝ) : ℝ :=
  ((univ.filter fun i => y i = 0 ∧ c < s i).card : ℝ) / rocNClf y 0

/-- The true positive rate `T(c) = #{i : y_i = 1, s_i > c} / n_1`. -/
@[book "def:clf-roc"]
noncomputable def rocTClf (s : o → ℝ) (y : o → Fin 2) (c : ℝ) : ℝ :=
  ((univ.filter fun i => y i = 1 ∧ c < s i).card : ℝ) / rocNClf y 1

/-- The ROC curve and its area: let `s_1, …, s_n` be scores of points with classes
`y_i ∈ {0, 1}`, with `n_1 ≥ 1` points of class 1 and `n_0 ≥ 1` of class 0. For a threshold `c`,
put `F(c) = #{i : y_i = 0, s_i > c} / n_0` and `T(c) = #{i : y_i = 1, s_i > c} / n_1`. The ROC
curve is the broken line through the points `(F(c), T(c))` in the order of falling `c`, from
`(0, 0)` to `(1, 1)`. A group of equal scores gives one straight segment. The area under the ROC
curve (AUC) is the area between this line and the horizontal axis.

In Lean: the curve is given by `rocFClf` and `rocTClf`. The segment of the group of scores
equal to `v` runs from `(F(v), T(v))` over the width `b_v / n_0` up to the height
`T(v) + a_v / n_1`, where `a_v` and `b_v` count the points of class 1 and 0 with score `v`.
The AUC is defined as the sum of the areas `b_v / n_0 · (T(v) + a_v / (2 n_1))` of these
trapezoids, as in the algorithm of the book. -/
@[book "def:clf-roc"]
noncomputable def aucClf (s : o → ℝ) (y : o → Fin 2) : ℝ :=
  ∑ v ∈ univ.image s, ((univ.filter fun i => y i = 0 ∧ s i = v).card : ℝ) / rocNClf y 0 *
    (rocTClf s y v + ((univ.filter fun i => y i = 1 ∧ s i = v).card : ℝ) / (2 * rocNClf y 1))

/-- The AUC counts pairs: the AUC equals
`1 / (n_0 n_1) ∑_{i : y_i = 1} ∑_{j : y_j = 0} (1{s_i > s_j} + 1/2 · 1{s_i = s_j})`.
So it is the probability that a random positive scores above a random negative, with ties
counted as one half.

In Lean: the identity holds without the assumptions `n_0, n_1 ≥ 1`, both sides being `0` when
a class is empty. -/
@[book "thm:clf-auc"]
theorem auc_pairs_clf (s : o → ℝ) (y : o → Fin 2) :
    aucClf s y = 1 / (rocNClf y 0 * rocNClf y 1) *
      ∑ i ∈ univ.filter (fun i => y i = 1), ∑ j ∈ univ.filter (fun j => y j = 0),
        ((if s j < s i then 1 else 0) + (if s i = s j then 1 else 0) / 2 : ℝ) := by
  set P : ℝ → ℝ := fun v => ((univ.filter fun i => y i = 1 ∧ v < s i).card : ℝ) with hP
  set a : ℝ → ℝ := fun v => ((univ.filter fun i => y i = 1 ∧ s i = v).card : ℝ) with ha
  have hg : ∀ j, ∑ i ∈ univ.filter (fun i => y i = 1),
      ((if s j < s i then 1 else 0) + (if s i = s j then 1 else 0) / 2 : ℝ) =
        P (s j) + a (s j) / 2 := by
    intro j
    rw [sum_add_distrib, ← sum_div, sum_boole, sum_boole, filter_filter, filter_filter]
  rw [sum_comm, sum_congr rfl fun j _ => hg j,
    ← sum_fiberwise_of_maps_to' (g := s) (t := univ.image s)
      (fun j _ => mem_image_of_mem s (mem_univ j)) (fun v => P v + a v / 2),
    mul_sum, aucClf]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_const, nsmul_eq_mul, filter_filter, rocTClf]
  ring

end Roc

end KnnRocClf

end Math3.C5
