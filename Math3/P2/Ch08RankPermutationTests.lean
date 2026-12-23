/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Probability.CDF
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Logic.Equiv.Bool
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Math3.P2.Ch01DescriptiveStatistics

/-!
# P2 Chapter 8: rank and permutation tests

This module states and proves results of Chapter 8 of the volume P2.

* Exchangeable variables, ranks and the permutation distribution of a statistic.
* The sign test, the signed-rank statistic and the Hodges-Lehmann estimator.
* The rank-sum statistic and the Mann-Whitney statistic, with `W = U + n(n + 1)/2` when there
  are no ties.
* Permutation p-values and permutation tests, and the count of values in a thin upper tail.
* The statistics of Kruskal and Wallis, of Spearman, of Kendall and of Kolmogorov and Smirnov.
* The exact level of permutation tests, and the validity of Monte Carlo p-values.
* The uniform law of the ranks, and the moments of the rank-sum statistic.
* The count of positive Walsh averages, the null law and the moments of the signed-rank statistic,
  and the interval from the sign test.
* The law of the Kolmogorov-Smirnov statistic does not depend on the continuous law of the sample.
* The bound of Hodges and Lehmann.

Not stated here: the limit law of the Kruskal-Wallis statistic, the asymptotic relative efficiency
and its value for the sign test.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P2

noncomputable section

open MeasureTheory Finset
open scoped ENNReal

/-! ### Exchangeability, ranks and permutation laws -/

/-- Random variables `Z_1, ..., Z_N` are **exchangeable** when, for every permutation `π` of
`{1, ..., N}`, the vector `(Z_{π(1)}, ..., Z_{π(N)})` has the same joint law as
`(Z_1, ..., Z_N)`. -/
@[book "def:perm-exchangeable"]
def PermExchangeable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (μ : Measure Ω)
    (Z : Fin N → Ω → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), μ.map (fun ω i => Z (σ i) ω) = μ.map (fun ω i => Z i ω)

/-- The rank of `z_i` among `z_1, ..., z_N` is `r_i = #{j : z_j ≤ z_i}`. -/
@[book "def:perm-rank"]
def permRank {N : ℕ} (z : Fin N → ℝ) (i : Fin N) : ℕ := #(univ.filter fun j => z j ≤ z i)

/-- A **rank statistic** is a test statistic that depends on the data only through their
ranks. -/
@[book "def:perm-rank"]
def PermRankStatistic {N : ℕ} (T : (Fin N → ℝ) → ℝ) : Prop :=
  ∃ g : (Fin N → ℕ) → ℝ, ∀ z, T z = g (permRank z)

/-- Let `T` be a statistic of a vector of `N` values, and `z` the data. The **permutation
distribution** of `T` is the law of `T(z ∘ Π)` for a permutation `Π` drawn uniformly from the
`N!` permutations, with `z` held fixed. -/
@[book "def:perm-permutation-distribution"]
def permDist {N : ℕ} (T : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : Measure ℝ :=
  ((N.factorial : ℝ≥0∞)⁻¹) • ∑ σ : Equiv.Perm (Fin N), Measure.dirac (T (z ∘ σ))

/-! ### One-sample tests -/

/-- The sign statistic `S`: the number of values above `m_0`. -/
@[book "def:perm-sign-test"]
def permSignStat {n : ℕ} (x : Fin n → ℝ) (m₀ : ℝ) : ℕ := #(univ.filter fun i => m₀ < x i)

/-- The **sign test** of `H_0 : m = m_0` rejects for values of `S` far from `n/2`. For an
observed count `s`, with `K ~ Bin(n, 1/2)`, its two-sided p-value is
`p = min(1, 2 min{P(K ≤ s), P(K ≥ s)})`. Values equal to `m_0` are dropped, and `n` is the
number of values left.

In Lean: the p-value, with the binomial chances written as sums. -/
@[book "def:perm-sign-test"]
def permSignPValue (n s : ℕ) : ℝ :=
  min 1 (2 * min (∑ j ∈ range (s + 1), (n.choose j : ℝ) / 2 ^ n)
    (∑ j ∈ Icc s n, (n.choose j : ℝ) / 2 ^ n))

/-- The signed-rank statistic is the sum of the ranks of the sizes of the positive values,
`W⁺ = ∑_{i : X_i > 0} R_i⁺`. The **Wilcoxon signed-rank test** of `H_0 : θ = 0` rejects when
`W⁺` is far from `n(n + 1)/4`.

In Lean: the statistic `W⁺`. -/
@[book "def:perm-signed-rank"]
def permSignedRank {n : ℕ} (x : Fin n → ℝ) : ℕ :=
  ∑ i ∈ univ.filter (fun i => 0 < x i), permRank (fun j => |x j|) i

/-- The **Hodges-Lehmann estimator** of the centre `θ` of a symmetric law is the median of the
Walsh averages `(X_i + X_j)/2`, `1 ≤ i ≤ j ≤ n`.

In Lean: the pairs `i ≤ j` are listed in some order by `Fintype.equivFin`. The median does not
depend on that order. -/
@[book "def:perm-hodges-lehmann"]
def permHodgesLehmann {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  descMedian fun k => (x ((Fintype.equivFin {p : Fin n × Fin n // p.1 ≤ p.2}).symm k).1.1 +
    x ((Fintype.equivFin {p : Fin n × Fin n // p.1 ≤ p.2}).symm k).1.2) / 2

/-! ### Two-sample tests -/

/-- Rank the `N` values of the pooled sample. The rank-sum statistic `W` is the sum of the ranks
of `Y_1, ..., Y_n`. The **rank-sum test**, or Wilcoxon-Mann-Whitney test, rejects `H_0` when
`W` is far from its mean `n(N + 1)/2`.

In Lean: the statistic `W` for the samples `x` of size `m` and `y` of size `n`, pooled as
`Fin.append x y`. -/
@[book "def:perm-rank-sum"]
def permRankSum {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) : ℕ :=
  ∑ j, permRank (Fin.append x y) (Fin.natAdd m j)

/-- The Mann-Whitney statistic is the number of pairs in which the `Y` is larger,
`U = #{(i, j) : X_i < Y_j}`. -/
@[book "def:perm-rank-sum"]
def permMannWhitney {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) : ℕ :=
  #(univ.filter fun p : Fin m × Fin n => x p.1 < y p.2)

/-- The ranks of distinct values sum to `n(n + 1)/2`. -/
theorem perm_rank_sum_distinct {n : ℕ} (y : Fin n → ℝ) (hy : Function.Injective y) :
    ∑ j, permRank y j = n * (n + 1) / 2 := by
  have hsym : ∑ j, permRank y j = ∑ j, #(univ.filter fun k => y j ≤ y k) := by
    simp only [permRank, card_filter]
    exact Finset.sum_comm
  have hpt : ∀ j k : Fin n, ((if y k ≤ y j then 1 else 0) + if y j ≤ y k then 1 else 0 : ℕ) =
      1 + if k = j then 1 else 0 := by
    intro j k
    rcases lt_trichotomy (y k) (y j) with h | h | h
    · have hne : k ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
      simp [h.le, not_le.2 h, hne]
    · have e := hy h
      subst e
      simp
    · have hne : k ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
      simp [h.le, not_le.2 h, hne]
  have h2 : (∑ j, permRank y j) * 2 = n * (n + 1) := by
    rw [mul_two]
    nth_rewrite 2 [hsym]
    simp only [permRank, card_filter]
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib, hpt]
    simp [sum_add_distrib, mul_add]
  exact (Nat.div_eq_of_eq_mul_left two_pos h2.symm).symm

/-- With no ties, `W = U + n(n + 1)/2`. -/
@[book "prop:perm-u-pairs"]
theorem perm_u_pairs {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (h : Function.Injective (Fin.append x y)) :
    permRankSum x y = permMannWhitney x y + n * (n + 1) / 2 := by
  have hy : Function.Injective y := by
    intro a b e
    have e' : Fin.append x y (Fin.natAdd m a) = Fin.append x y (Fin.natAdd m b) := by
      simp only [Fin.append_right, e]
    simpa using h e'
  have hxy : ∀ i j, x i ≠ y j := by
    intro i j e
    have e' : Fin.append x y (Fin.castAdd n i) = Fin.append x y (Fin.natAdd m j) := by
      simp only [Fin.append_left, Fin.append_right, e]
    have hv := congrArg Fin.val (h e')
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    have := i.isLt
    omega
  rw [← perm_rank_sum_distinct y hy]
  simp only [permRankSum, permMannWhitney, permRank, card_filter, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, Fintype.sum_prod_type_right, sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (x i) (y j) with hl | hl | hl
  · simp [hl, hl.le]
  · exact absurd hl (hxy i j)
  · simp [not_le.2 hl, not_lt.2 hl.le]

/-! ### Permutation tests -/

/-- The permutation p-value of the data `z` is the share of the permutations that give `T` a
value at least the observed one: `p(z) = #{π : T(z ∘ π) ≥ T(z)} / N!`. -/
@[book "def:perm-permutation-test"]
def permPValue {N : ℕ} (T : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : ℝ :=
  (#(univ.filter fun σ : Equiv.Perm (Fin N) => T z ≤ T (z ∘ σ)) : ℝ) / N.factorial

/-- The **permutation test** at the level `α` rejects `H_0` when `p(z) ≤ α`. -/
@[book "def:perm-permutation-test"]
def PermTestRejects {N : ℕ} (T : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) (α : ℝ) : Prop :=
  permPValue T z ≤ α

/-- The share `q_k = #{j : t_j ≥ t_k} / M`. -/
def permQ {M : ℕ} (t : Fin M → ℝ) (k : Fin M) : ℝ := (#(univ.filter fun j => t k ≤ t j) : ℝ) / M

/-- Let `t_1, ..., t_M` be real numbers, `q_k = #{j : t_j ≥ t_k} / M`, and `α ∈ (0, 1)`. Then
`#{k : q_k ≤ α} ≤ α M`.

In Lean: for every `α > 0`. -/
@[book "lem:perm-count"]
theorem perm_count {M : ℕ} (t : Fin M → ℝ) {α : ℝ} (hα : 0 < α) :
    (#(univ.filter fun k => permQ t k ≤ α) : ℝ) ≤ α * M := by
  rcases (univ.filter fun k => permQ t k ≤ α).eq_empty_or_nonempty with h | h
  · rw [h, card_empty, Nat.cast_zero]
    exact mul_nonneg hα.le (Nat.cast_nonneg M)
  obtain ⟨k₀, hk₀, hmin⟩ := exists_min_image _ t h
  have hsub : (univ.filter fun k => permQ t k ≤ α) ⊆ univ.filter fun j => t k₀ ≤ t j := by
    intro k hk
    rw [mem_filter]
    exact ⟨mem_univ k, hmin k hk⟩
  have hq : permQ t k₀ ≤ α := (mem_filter.1 hk₀).2
  have hM : (0 : ℝ) < M := by
    have : 0 < M := Fin.pos k₀
    exact_mod_cast this
  rw [permQ, div_le_iff₀ hM] at hq
  calc (#(univ.filter fun k => permQ t k ≤ α) : ℝ)
      ≤ #(univ.filter fun j => t k₀ ≤ t j) := by exact_mod_cast card_le_card hsub
    _ ≤ α * M := hq

/-! ### More samples, association and goodness of fit -/

/-- The Kruskal-Wallis statistic is
`H = 12/(N(N + 1)) ∑_{i=1}^k n_i (R̄_i - (N + 1)/2)²`. The **Kruskal-Wallis test** rejects `H_0`
for large `H`.

In Lean: the pooled data `z`, with the group `g j` of each value. `n_i` is the size of group
`i` and `R̄_i` the mean rank in group `i`. -/
@[book "def:perm-kruskal-wallis"]
def permKruskalWallis {N k : ℕ} (z : Fin N → ℝ) (g : Fin N → Fin k) : ℝ :=
  12 / (N * (N + 1)) * ∑ i, (#(univ.filter fun j => g j = i) : ℝ) *
    ((∑ j ∈ univ.filter (fun j => g j = i), (permRank z j : ℝ)) /
      #(univ.filter fun j => g j = i) - (N + 1) / 2) ^ 2

/-- The **Spearman rank correlation** `ρ_s` is the correlation of the pairs `(R_i, S_i)`, where
`R` and `S` are the ranks of the `x` and of the `y` values. -/
@[book "def:perm-spearman"]
def permSpearman {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  let r : Fin n → ℝ := fun i => permRank x i
  let s : Fin n → ℝ := fun i => permRank y i
  (∑ i, (r i - descMean r) * (s i - descMean s)) /
    √((∑ i, (r i - descMean r) ^ 2) * ∑ i, (s i - descMean s) ^ 2)

/-- Call the pairs `i < j` concordant when `(X_i - X_j)(Y_i - Y_j) > 0` and discordant when it
is negative. With `C` concordant and `D` discordant pairs, **Kendall's tau** is
`τ = (C - D)/(n(n - 1)/2)`. -/
@[book "def:perm-spearman"]
def permKendall {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ((#(univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧
      0 < (x p.1 - x p.2) * (y p.1 - y p.2)) : ℝ) -
    #(univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧
      (x p.1 - x p.2) * (y p.1 - y p.2) < 0)) / (n * (n - 1) / 2)

/-- For an i.i.d. sample with empirical distribution function `F_n` and a continuous
distribution function `F_0`, the Kolmogorov-Smirnov statistic is `D_n = sup_x |F_n(x) - F_0(x)|`.
The **Kolmogorov-Smirnov test** of `H_0`: "the law is `F_0`" rejects for large `D_n`.

In Lean: the statistic `D_n` of the data `x`. -/
@[book "def:perm-ks"]
def permKs {n : ℕ} (x : Fin n → ℝ) (F₀ : ℝ → ℝ) : ℝ := ⨆ t, |descEcdf x t - F₀ t|

section

open ProbabilityTheory

/-! ### Averages over the permutations -/

section Exact

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {Z : Fin N → Ω → ℝ}

theorem perm_comp_measurable (hZ : ∀ i, Measurable (Z i)) (σ : Equiv.Perm (Fin N)) :
    Measurable fun ω => (fun i => Z i ω) ∘ σ :=
  Measurable.of_eval fun i => hZ (σ i)

theorem perm_exch_measure (h : PermExchangeable μ Z) (hZ : ∀ i, Measurable (Z i))
    (σ : Equiv.Perm (Fin N)) {A : Set (Fin N → ℝ)} (hA : MeasurableSet A) :
    μ.real {ω | (fun i => Z i ω) ∘ σ ∈ A} = μ.real {ω | (fun i => Z i ω) ∈ A} := by
  have h1 : Measurable fun ω i => Z (σ i) ω := Measurable.of_eval fun i => hZ (σ i)
  have h2 : Measurable fun ω i => Z i ω := Measurable.of_eval hZ
  have e := congrArg (fun ν : Measure (Fin N → ℝ) => ν.real A) (h σ)
  simp only [map_measureReal_apply h1 hA, map_measureReal_apply h2 hA] at e
  exact e

theorem perm_exch_integral (h : PermExchangeable μ Z) (hZ : ∀ i, Measurable (Z i))
    (σ : Equiv.Perm (Fin N)) {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) :
    ∫ ω, f ((fun i => Z i ω) ∘ σ) ∂μ = ∫ ω, f (fun i => Z i ω) ∂μ := by
  have h1 : Measurable fun ω i => Z (σ i) ω := Measurable.of_eval fun i => hZ (σ i)
  have h2 : Measurable fun ω i => Z i ω := Measurable.of_eval hZ
  have e1 := integral_map (μ := μ) h1.aemeasurable hf.aestronglyMeasurable
  have e2 := integral_map (μ := μ) h2.aemeasurable hf.aestronglyMeasurable
  rw [h σ, e2] at e1
  exact e1.symm

variable [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] in
theorem perm_count_fun (Z : Fin N → Ω → ℝ) (A : Set (Fin N → ℝ)) [DecidablePred (· ∈ A)] :
    (fun ω => (#(univ.filter fun σ : Equiv.Perm (Fin N) => (fun i => Z i ω) ∘ σ ∈ A) : ℝ)) =
      fun ω => ∑ σ : Equiv.Perm (Fin N),
        {ω | (fun i => Z i ω) ∘ σ ∈ A}.indicator (1 : Ω → ℝ) ω := by
  ext ω
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun σ _ => ?_
  by_cases h : (fun i => Z i ω) ∘ σ ∈ A
  · rw [ite_eq_left h,
      Set.indicator_of_mem (show ω ∈ {ω | (fun i => Z i ω) ∘ σ ∈ A} from h)]
    simp
  · rw [ite_eq_right h,
      Set.indicator_of_notMem (show ω ∉ {ω | (fun i => Z i ω) ∘ σ ∈ A} from h)]
    simp

theorem perm_count_integrable (hZ : ∀ i, Measurable (Z i)) {A : Set (Fin N → ℝ)}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    Integrable (fun ω =>
      (#(univ.filter fun σ : Equiv.Perm (Fin N) => (fun i => Z i ω) ∘ σ ∈ A) : ℝ)) μ := by
  rw [perm_count_fun]
  exact integrable_finsetSum _ fun σ _ =>
    (integrable_const (1 : ℝ)).indicator (perm_comp_measurable hZ σ hA)

/-- For exchangeable variables, `N! P(Z ∈ A)` is the mean of the number of the permutations `σ`
with `Z ∘ σ ∈ A`. -/
theorem perm_exch_count (h : PermExchangeable μ Z) (hZ : ∀ i, Measurable (Z i))
    {A : Set (Fin N → ℝ)} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    (N.factorial : ℝ) * μ.real {ω | (fun i => Z i ω) ∈ A} =
      ∫ ω, (#(univ.filter fun σ : Equiv.Perm (Fin N) => (fun i => Z i ω) ∘ σ ∈ A) : ℝ) ∂μ := by
  have h0 : ∀ σ : Equiv.Perm (Fin N), Integrable (fun ω =>
      {ω | (fun i => Z i ω) ∘ σ ∈ A}.indicator (1 : Ω → ℝ) ω) μ := fun σ =>
    (integrable_const (1 : ℝ)).indicator (perm_comp_measurable hZ σ hA)
  rw [perm_count_fun, integral_finsetSum _ fun σ _ => h0 σ]
  have h1 : ∀ σ : Equiv.Perm (Fin N),
      ∫ ω, {ω | (fun i => Z i ω) ∘ σ ∈ A}.indicator (1 : Ω → ℝ) ω ∂μ =
        μ.real {ω | (fun i => Z i ω) ∈ A} := by
    intro σ
    exact (integral_indicator_one (μ := μ) (s := {ω | (fun i => Z i ω) ∘ σ ∈ A})
      (perm_comp_measurable hZ σ hA)).trans (perm_exch_measure h hZ σ hA)
  rw [sum_congr rfl fun σ _ => h1 σ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- A bound for the number of permutations, for all data, gives a bound for the probabilities. -/
theorem perm_exch_sum_le {ι : Type*} [Fintype ι] (h : PermExchangeable μ Z)
    (hZ : ∀ i, Measurable (Z i)) {A : ι → Set (Fin N → ℝ)} (hA : ∀ i, MeasurableSet (A i)) {c : ℝ}
    (hc : ∀ (z : Fin N → ℝ) (s : ι → Finset (Equiv.Perm (Fin N))),
      (∀ i σ, σ ∈ s i ↔ z ∘ σ ∈ A i) → ∑ i, (#(s i) : ℝ) ≤ c) :
    (N.factorial : ℝ) * ∑ i, μ.real {ω | (fun k => Z k ω) ∈ A i} ≤ c := by
  classical
  have h0 : ∀ i, ∃ F : Ω → ℝ, Integrable F μ ∧
      (N.factorial : ℝ) * μ.real {ω | (fun k => Z k ω) ∈ A i} = ∫ ω, F ω ∂μ ∧
      ∀ ω, ∃ s : Finset (Equiv.Perm (Fin N)),
        (∀ σ, σ ∈ s ↔ (fun k => Z k ω) ∘ σ ∈ A i) ∧ F ω = (#s : ℝ) := fun i =>
    ⟨_, perm_count_integrable hZ (hA i), perm_exch_count h hZ (hA i), fun ω =>
      ⟨univ.filter fun σ : Equiv.Perm (Fin N) => (fun k => Z k ω) ∘ σ ∈ A i,
        fun σ => mem_filter.trans (and_iff_right (mem_univ σ)), rfl⟩⟩
  choose F hF1 hF2 hF3 using h0
  have h1 : (N.factorial : ℝ) * ∑ i, μ.real {ω | (fun k => Z k ω) ∈ A i} =
      ∫ ω, ∑ i, F i ω ∂μ := by
    rw [integral_finsetSum _ fun i _ => hF1 i, mul_sum]
    exact sum_congr rfl fun i _ => hF2 i
  have h2 : ∀ ω, ∑ i, F i ω ≤ c := fun ω => by
    choose s hs1 hs2 using fun i => hF3 i ω
    rw [sum_congr rfl fun i _ => hs2 i]
    exact hc _ s hs1
  have h3 : ∫ ω, ∑ i, F i ω ∂μ ≤ ∫ _, c ∂μ :=
    integral_mono (integrable_finsetSum _ fun i _ => hF1 i) (integrable_const c) h2
  rw [integral_const, probReal_univ, one_smul] at h3
  rw [h1]
  exact h3

/-- If the number of permutations is almost surely `c`, then this gives the probability. -/
theorem perm_exch_eq (h : PermExchangeable μ Z) (hZ : ∀ i, Measurable (Z i))
    {A : Set (Fin N → ℝ)} (hA : MeasurableSet A) {c : ℝ}
    (hc : ∀ᵐ ω ∂μ, ∀ s : Finset (Equiv.Perm (Fin N)),
      (∀ σ, σ ∈ s ↔ (fun k => Z k ω) ∘ σ ∈ A) → (#s : ℝ) = c) :
    (N.factorial : ℝ) * μ.real {ω | (fun k => Z k ω) ∈ A} = c := by
  classical
  have h1 : (fun ω => (#(univ.filter fun σ : Equiv.Perm (Fin N) =>
      (fun k => Z k ω) ∘ σ ∈ A) : ℝ)) =ᵐ[μ] fun _ => c :=
    hc.mono fun ω hω => hω _ fun σ => mem_filter.trans (and_iff_right (mem_univ σ))
  rw [perm_exch_count h hZ hA, integral_congr_ae h1, integral_const, probReal_univ, one_smul]

theorem perm_pvalue_measurable {T : (Fin N → ℝ) → ℝ} (hT : Measurable T) :
    Measurable (permPValue T) := by
  have h : permPValue T = fun z => (∑ σ : Equiv.Perm (Fin N),
      if T z ≤ T (z ∘ σ) then (1 : ℝ) else 0) / N.factorial := by
    ext z
    rw [permPValue, card_filter]
    push_cast
    rfl
  rw [h]
  refine (Finset.measurable_sum _ fun σ _ => ?_).div_const _
  exact Measurable.ite (measurableSet_le hT
    (hT.comp (Measurable.of_eval fun i => measurable_pi_apply (σ i))))
    measurable_const measurable_const

/-- For fixed data, at most `α N!` permutations give a p-value of at most `α`. -/
theorem perm_pvalue_count (T : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) {α : ℝ} (hα : 0 < α) :
    (#(univ.filter fun σ : Equiv.Perm (Fin N) => permPValue T (z ∘ σ) ≤ α) : ℝ) ≤
      α * N.factorial := by
  have hcard : Fintype.card (Equiv.Perm (Fin N)) = N.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  set e := Fintype.equivFinOfCardEq hcard with he
  set t : Fin N.factorial → ℝ := fun k => T (z ∘ e.symm k) with ht
  have hq : ∀ σ : Equiv.Perm (Fin N), permPValue T (z ∘ σ) = permQ t (e σ) := by
    intro σ
    rw [permPValue, permQ]
    congr 2
    rw [card_filter, card_filter]
    refine Fintype.sum_equiv ((Equiv.mulLeft σ).trans e) _ _ fun τ => ?_
    simp only [ht, Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.symm_apply_apply,
      Equiv.Perm.coe_mul, Function.comp_assoc]
  have hc : #(univ.filter fun σ : Equiv.Perm (Fin N) => permPValue T (z ∘ σ) ≤ α) =
      #(univ.filter fun k => permQ t k ≤ α) := by
    rw [card_filter, card_filter]
    refine Fintype.sum_equiv e _ _ fun σ => ?_
    simp only [hq σ]
  rw [hc]
  exact perm_count t hα

/-- If `Z` is exchangeable under `H_0`, then `P_{H_0}(p(Z) ≤ α) ≤ α` for every `α ∈ (0, 1)` and
every statistic `T`.

In Lean: for every measurable `T` and every `α > 0`. -/
@[book "thm:perm-exact-level"]
theorem perm_exact_level (h : PermExchangeable μ Z) (hZ : ∀ i, Measurable (Z i))
    {T : (Fin N → ℝ) → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 < α) :
    μ.real {ω | permPValue T (fun i => Z i ω) ≤ α} ≤ α := by
  have h1 := perm_exch_sum_le (ι := Unit) h hZ (A := fun _ => {z | permPValue T z ≤ α})
    (fun _ => measurableSet_le (perm_pvalue_measurable hT) measurable_const)
    (c := α * N.factorial) fun z s hs => by
      have h2 : s () = univ.filter fun σ : Equiv.Perm (Fin N) => permPValue T (z ∘ σ) ≤ α := by
        ext σ
        rw [hs, mem_filter]
        exact (and_iff_right (mem_univ σ)).symm
      rw [Fintype.sum_unique]
      change (#(s ()) : ℝ) ≤ _
      rw [h2]
      exact perm_pvalue_count T z hα
  rw [Fintype.sum_unique, mul_comm] at h1
  have hN : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  exact le_of_mul_le_mul_right h1 hN

/-! ### Monte Carlo p-values -/

theorem permQ_comp {M : ℕ} (t : Fin M → ℝ) (s : Equiv.Perm (Fin M)) (k : Fin M) :
    permQ (t ∘ s) k = permQ t (s k) := by
  rw [permQ, permQ, card_filter, card_filter]
  congr 2
  exact Fintype.sum_equiv s _ _ fun j => rfl

/-- The Monte Carlo p-value `p̂ = (1 + #{b : T(z ∘ Π_b) ≥ T(z)})/(1 + B)`. -/
def permMonteCarlo {B : ℕ} (T : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ)
    (π : Fin B → Equiv.Perm (Fin N)) : ℝ :=
  (1 + #(univ.filter fun b => T z ≤ T (z ∘ π b))) / (1 + B)

theorem perm_monte_carlo_measurable {B : ℕ} {T : (Fin N → ℝ) → ℝ} (hT : Measurable T)
    (π : Fin B → Equiv.Perm (Fin N)) : Measurable fun z => permMonteCarlo T z π := by
  have h : (fun z => permMonteCarlo T z π) = fun z => (1 + ∑ b,
      if T z ≤ T (z ∘ π b) then (1 : ℝ) else 0) / (1 + B) := by
    ext z
    rw [permMonteCarlo, card_filter]
    push_cast
    rfl
  rw [h]
  refine ((Finset.measurable_sum _ fun b _ => ?_).const_add 1).div_const _
  exact Measurable.ite (measurableSet_le hT
    (hT.comp (Measurable.of_eval fun i => measurable_pi_apply (π b i))))
    measurable_const measurable_const

theorem perm_monte_carlo_eq {B : ℕ} (T : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) (π : Fin B → Equiv.Perm (Fin N)) :
    permMonteCarlo T (z ∘ σ) π =
      permQ (fun j => T (z ∘ (Fin.cons σ (fun b => σ * π b) : Fin (B + 1) → _) j)) 0 := by
  rw [permMonteCarlo, permQ, card_filter, card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, le_refl, ite_true, Equiv.Perm.coe_mul,
    Function.comp_assoc]
  push_cast
  ring

/-- For fixed data, the choices of `B + 1` permutations with a Monte Carlo p-value of at most
`α` are at most the share `α` of all choices. -/
theorem perm_monte_carlo_count {B : ℕ} (T : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) {α : ℝ}
    (hα : 0 < α) :
    ∑ π : Fin B → Equiv.Perm (Fin N), (#(univ.filter fun σ : Equiv.Perm (Fin N) =>
      permMonteCarlo T (z ∘ σ) π ≤ α) : ℝ) ≤ α * (N.factorial : ℝ) ^ (B + 1) := by
  set t : (Fin (B + 1) → Equiv.Perm (Fin N)) → Fin (B + 1) → ℝ := fun ρ j => T (z ∘ ρ j) with ht
  have hinj : ∑ π : Fin B → Equiv.Perm (Fin N), #(univ.filter fun σ : Equiv.Perm (Fin N) =>
      permMonteCarlo T (z ∘ σ) π ≤ α) ≤ #(univ.filter fun ρ => permQ (t ρ) 0 ≤ α) := by
    simp only [card_filter]
    rw [← Fintype.sum_prod_type (f := fun p : (Fin B → Equiv.Perm (Fin N)) × Equiv.Perm (Fin N) =>
      if permMonteCarlo T (z ∘ p.2) p.1 ≤ α then 1 else 0), ← card_filter, ← card_filter]
    refine card_le_card_of_injOn (fun p => Fin.cons p.2 fun b => p.2 * p.1 b) ?_ ?_
    · intro p hp
      have h1 := (mem_filter.1 hp).2
      rw [perm_monte_carlo_eq] at h1
      exact mem_filter.2 ⟨mem_univ _, h1⟩
    · intro p _ p' _ he
      have h0 : p.2 = p'.2 := by simpa using congrFun he 0
      have h1 : p.1 = p'.1 := by
        ext1 b
        have := congrFun he b.succ
        simp only [Fin.cons_succ, h0] at this
        exact mul_left_cancel this
      exact Prod.ext h1 h0
  have hsym : ∀ k, #(univ.filter fun ρ => permQ (t ρ) 0 ≤ α) =
      #(univ.filter fun ρ => permQ (t ρ) k ≤ α) := by
    intro k
    rw [card_filter, card_filter]
    refine Fintype.sum_equiv ((Equiv.swap 0 k).arrowCongr (Equiv.refl _)) _ _ fun ρ => ?_
    have h1 : t (((Equiv.swap 0 k).arrowCongr (Equiv.refl _)) ρ) = t ρ ∘ Equiv.swap 0 k := by
      ext j
      simp [ht, Equiv.arrowCongr]
    rw [h1, permQ_comp, Equiv.swap_apply_right]
  have hsum : ((B + 1 : ℕ) : ℝ) * #(univ.filter fun ρ => permQ (t ρ) 0 ≤ α) ≤
      ((B + 1 : ℕ) : ℝ) * (α * (N.factorial : ℝ) ^ (B + 1)) := by
    have h1 : (B + 1) * #(univ.filter fun ρ => permQ (t ρ) 0 ≤ α) =
        ∑ ρ, #(univ.filter fun k => permQ (t ρ) k ≤ α) := by
      have h2 : ∑ k : Fin (B + 1), #(univ.filter fun ρ => permQ (t ρ) k ≤ α) =
          (B + 1) * #(univ.filter fun ρ => permQ (t ρ) 0 ≤ α) := by
        rw [sum_congr rfl fun k _ => (hsym k).symm, sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul]
      rw [← h2]
      simp only [card_filter]
      exact sum_comm
    calc ((B + 1 : ℕ) : ℝ) * #(univ.filter fun ρ => permQ (t ρ) 0 ≤ α)
        = ∑ ρ, (#(univ.filter fun k => permQ (t ρ) k ≤ α) : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ _ρ : Fin (B + 1) → Equiv.Perm (Fin N), α * ((B + 1 : ℕ) : ℝ) :=
          sum_le_sum fun ρ _ => perm_count (t ρ) hα
      _ = ((B + 1 : ℕ) : ℝ) * (α * (N.factorial : ℝ) ^ (B + 1)) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hB : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by exact_mod_cast B.succ_pos
  refine le_trans ?_ (le_of_mul_le_mul_left hsum hB)
  exact_mod_cast hinj

/-- If `Z` is exchangeable under `H_0` and `Π_1, ..., Π_B` are independent uniform permutations,
independent of `Z`, then `P_{H_0}(p̂ ≤ α) ≤ α` for every `α ∈ (0, 1)` and every `B`.

In Lean: for every measurable `T` and every `α > 0`. Each of the `(N!)^B` values `π` of
`(Π_1, ..., Π_B)` has the same chance and is independent of `Z`, so the probability is the mean
over `π` of the chance of `p̂ ≤ α` for this `π`. -/
@[book "prop:perm-monte-carlo-valid"]
theorem perm_monte_carlo_valid (h : PermExchangeable μ Z) (hZ : ∀ i, Measurable (Z i))
    {T : (Fin N → ℝ) → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 < α) (B : ℕ) :
    (∑ π : Fin B → Equiv.Perm (Fin N),
      μ.real {ω | permMonteCarlo T (fun i => Z i ω) π ≤ α}) / (N.factorial : ℝ) ^ B ≤ α := by
  have hN : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h1 : (N.factorial : ℝ) * ∑ π : Fin B → Equiv.Perm (Fin N),
      μ.real {ω | permMonteCarlo T (fun i => Z i ω) π ≤ α} ≤ α * (N.factorial : ℝ) ^ (B + 1) := by
    refine perm_exch_sum_le h hZ (A := fun π : Fin B → Equiv.Perm (Fin N) =>
      {z | permMonteCarlo T z π ≤ α})
      (fun π => measurableSet_le (perm_monte_carlo_measurable hT π) measurable_const)
      fun z s hs => ?_
    have h2 : ∀ π, s π = univ.filter fun σ : Equiv.Perm (Fin N) =>
        permMonteCarlo T (z ∘ σ) π ≤ α := by
      intro π
      ext σ
      rw [hs, mem_filter]
      exact (and_iff_right (mem_univ σ)).symm
    simp only [h2]
    exact perm_monte_carlo_count T z hα
  rw [pow_succ] at h1
  rw [div_le_iff₀ (pow_pos hN B)]
  refine le_of_mul_le_mul_left ?_ hN
  linarith

/-! ### The law of the ranks -/

theorem perm_rank_comp (z : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    permRank (z ∘ σ) i = permRank z (σ i) := by
  rw [permRank, permRank, card_filter, card_filter]
  exact Fintype.sum_equiv σ _ _ fun j => rfl

theorem perm_rank_measurable (i : Fin N) : Measurable fun z : Fin N → ℝ => permRank z i := by
  simp only [permRank, card_filter]
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.ite (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i))
      measurable_const measurable_const

theorem perm_rank_pos (z : Fin N → ℝ) (i : Fin N) : 1 ≤ permRank z i :=
  card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, le_rfl⟩⟩

theorem perm_rank_le (z : Fin N → ℝ) (i : Fin N) : permRank z i ≤ N :=
  (card_filter_le _ _).trans (by simp)

/-- With no ties, the ranks are a permutation of `1, ..., N`. -/
theorem perm_rank_equiv {z : Fin N → ℝ} (hz : Function.Injective z) :
    ∃ ρ : Equiv.Perm (Fin N), ∀ i, permRank z i = (ρ i).val + 1 := by
  have hlt : ∀ i, permRank z i - 1 < N := fun i => by
    have h1 := perm_rank_pos z i
    have h2 := perm_rank_le z i
    omega
  have hmono : ∀ i j, z i < z j → permRank z i < permRank z j := by
    intro i j hij
    refine card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩
    · exact mem_filter.2 ⟨mem_univ k, ((mem_filter.1 hk).2).trans hij.le⟩
    · have h1 := (mem_filter.1 (hsub (mem_filter.2 ⟨mem_univ j, le_rfl⟩))).2
      exact absurd h1 (not_le.2 hij)
  have hinj : Function.Injective fun i => (⟨permRank z i - 1, hlt i⟩ : Fin N) := by
    intro i j hij
    have h1 : permRank z i - 1 = permRank z j - 1 := congrArg Fin.val hij
    have h2 := perm_rank_pos z i
    have h3 := perm_rank_pos z j
    rcases lt_trichotomy (z i) (z j) with h | h | h
    · have := hmono i j h
      omega
    · exact hz h
    · have := hmono j i h
      omega
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), fun i => ?_⟩
  have h2 := perm_rank_pos z i
  change permRank z i = permRank z i - 1 + 1
  omega

omit [IsProbabilityMeasure μ] in
theorem perm_ae_injective (hne : ∀ i j, i ≠ j → μ {ω | Z i ω = Z j ω} = 0) :
    ∀ᵐ ω ∂μ, Function.Injective fun i => Z i ω := by
  have h1 : ∀ i j, ∀ᵐ ω ∂μ, i ≠ j → Z i ω ≠ Z j ω := by
    intro i j
    by_cases hij : i = j
    · exact ae_of_all _ fun ω h => absurd hij h
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hne i j hij)] with ω hω _
      exact hω
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => h1 i j] with ω hω i j he
  by_contra hij
  exact hω i j hij he

/-- Let `Z_1, ..., Z_N` be exchangeable, with `P(Z_i = Z_j) = 0` for `i ≠ j`. Then the rank
vector `R` is uniform on the `N!` permutations of `{1, ..., N}`: `P(R = r) = 1/N!` for each
permutation `r`. This holds for an i.i.d. sample from a continuous law.

In Lean: the first two sentences. `r` is a permutation of `0, ..., N - 1`, and the value of the
rank is `r i + 1`. -/
@[book "thm:perm-ranks-uniform"]
theorem perm_ranks_uniform (h : PermExchangeable μ Z) (hZ : ∀ i, Measurable (Z i))
    (hne : ∀ i j, i ≠ j → μ {ω | Z i ω = Z j ω} = 0) (r : Equiv.Perm (Fin N)) :
    μ.real {ω | ∀ i, permRank (fun i => Z i ω) i = (r i).val + 1} = 1 / N.factorial := by
  have hN : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  have hA : MeasurableSet {z : Fin N → ℝ | ∀ i, permRank z i = (r i).val + 1} := by
    have he : {z : Fin N → ℝ | ∀ i, permRank z i = (r i).val + 1} =
        ⋂ i, (fun z : Fin N → ℝ => permRank z i) ⁻¹' {(r i).val + 1} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    rw [he]
    exact MeasurableSet.iInter fun i => perm_rank_measurable i (measurableSet_singleton _)
  have hc := perm_exch_eq h hZ hA (c := 1) <| (perm_ae_injective hne).mono fun ω hω s hs => by
    obtain ⟨ρ, hρ⟩ := perm_rank_equiv hω
    have h1 : s = {ρ⁻¹ * r} := by
      ext σ
      rw [hs, mem_singleton, Set.mem_ofPred_eq]
      simp only [perm_rank_comp, hρ, Nat.add_right_cancel_iff, Fin.val_inj]
      rw [eq_inv_mul_iff_mul_eq]
      exact ⟨fun hh => Equiv.ext hh, fun hh i => by rw [← hh]; rfl⟩
    rw [h1, card_singleton, Nat.cast_one]
  rw [eq_div_iff hN, mul_comm]
  exact hc

theorem perm_iid_exchangeable {ν : Measure ℝ} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z μ) (hid : ∀ i, μ.map (Z i) = ν) : PermExchangeable μ Z := by
  intro σ
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (hZ (σ i)).aemeasurable).1
    (hind.precomp σ.injective),
    (iIndepFun_iff_map_fun_eq_pi_map fun i => (hZ i).aemeasurable).1 hind]
  simp only [hid]

theorem perm_iid_ties {ν : Measure ℝ} [NullSingletonClass ν] (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z μ) (hid : ∀ i, μ.map (Z i) = ν) (i j : Fin N) (hij : i ≠ j) :
    μ {ω | Z i ω = Z j ω} = 0 := by
  have : IsProbabilityMeasure ν := by
    rw [← hid i]
    exact (Measure.isProbabilityMeasure_map_iff (hZ i).aemeasurable).2 inferInstance
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map (hZ i).aemeasurable (hZ j).aemeasurable).1
    (hind.indepFun hij)
  rw [hid i, hid j] at h1
  have h2 : (ν.prod ν) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.measure_prod_null hD]
    refine ae_of_all _ fun x => ?_
    have h3 : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact eq_comm
    change ν (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
    rw [h3, measure_singleton]
  rw [← h1, Measure.map_apply ((hZ i).prodMk (hZ j)) hD] at h2
  exact h2

/-- Let `Z_1, ..., Z_N` be exchangeable, with `P(Z_i = Z_j) = 0` for `i ≠ j`. Then the rank
vector `R` is uniform on the `N!` permutations of `{1, ..., N}`: `P(R = r) = 1/N!` for each
permutation `r`. This holds for an i.i.d. sample from a continuous law.

In Lean: the last sentence. A continuous law is a law with no atoms. -/
@[book "thm:perm-ranks-uniform"]
theorem perm_ranks_uniform_iid {ν : Measure ℝ} [NullSingletonClass ν] (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z μ) (hid : ∀ i, μ.map (Z i) = ν) (r : Equiv.Perm (Fin N)) :
    μ.real {ω | ∀ i, permRank (fun i => Z i ω) i = (r i).val + 1} = 1 / N.factorial :=
  perm_ranks_uniform (perm_iid_exchangeable hZ hind hid) hZ (perm_iid_ties hZ hind hid) r

/-! ### Moments of the rank sum -/

theorem perm_sum_ranks {z : Fin N → ℝ} (hz : Function.Injective z) :
    ∑ i, (permRank z i : ℝ) = (N : ℝ) * (N + 1) / 2 ∧
      ∑ i, (permRank z i : ℝ) ^ 2 = (N : ℝ) * (N + 1) * (2 * N + 1) / 6 := by
  obtain ⟨ρ, hρ⟩ := perm_rank_equiv hz
  have h1 : ∀ m : ℕ, ∑ k ∈ range m, ((k : ℝ) + 1) = (m : ℝ) * (m + 1) / 2 ∧
      ∑ k ∈ range m, ((k : ℝ) + 1) ^ 2 = (m : ℝ) * (m + 1) * (2 * m + 1) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, ih.1, ih.2]
      push_cast
      constructor <;> ring
  constructor
  · rw [← (h1 N).1, sum_range]
    refine Fintype.sum_equiv ρ _ _ fun i => ?_
    rw [hρ i]
    push_cast
    rfl
  · rw [← (h1 N).2, sum_range]
    refine Fintype.sum_equiv ρ _ _ fun i => ?_
    rw [hρ i]
    push_cast
    rfl

/-- The moments of the ranks of exchangeable variables with no ties. -/
theorem perm_rank_moments (h : PermExchangeable μ Z) (hZ : ∀ i, Measurable (Z i))
    (hne : ∀ i j, i ≠ j → μ {ω | Z i ω = Z j ω} = 0) :
    (∀ a, ∫ ω, (permRank (fun i => Z i ω) a : ℝ) ∂μ = (N + 1) / 2) ∧
    (∀ a, ∫ ω, (permRank (fun i => Z i ω) a : ℝ) * permRank (fun i => Z i ω) a ∂μ =
      (N + 1) * (2 * N + 1) / 6) ∧
    ∀ a b, a ≠ b → ∫ ω, (permRank (fun i => Z i ω) a : ℝ) * permRank (fun i => Z i ω) b ∂μ =
      (N + 1) * (3 * N + 2) / 12 := by
  have hZv : Measurable fun ω i => Z i ω := Measurable.of_eval hZ
  have hRz : ∀ a : Fin N, Measurable fun z : Fin N → ℝ => (permRank z a : ℝ) := fun a =>
    measurable_from_top.comp (perm_rank_measurable a)
  have hRb : ∀ (z : Fin N → ℝ) a, ‖(permRank z a : ℝ)‖ ≤ N := fun z a => by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast perm_rank_le z a
  have hint1 : ∀ a, Integrable (fun ω => (permRank (fun i => Z i ω) a : ℝ)) μ := fun a =>
    Integrable.of_bound ((hRz a).comp hZv).aestronglyMeasurable N (ae_of_all _ fun ω => hRb _ a)
  have hint2 : ∀ a b, Integrable
      (fun ω => (permRank (fun i => Z i ω) a : ℝ) * permRank (fun i => Z i ω) b) μ := fun a b =>
    (hint1 b).bdd_mul ((hRz a).comp hZv).aestronglyMeasurable (ae_of_all _ fun ω => hRb _ a)
  have hinj := perm_ae_injective hne
  have hE1 : ∀ a b, ∫ ω, (permRank (fun i => Z i ω) a : ℝ) ∂μ =
      ∫ ω, (permRank (fun i => Z i ω) b : ℝ) ∂μ := by
    intro a b
    have := perm_exch_integral h hZ (Equiv.swap a b) (hRz a)
    simpa only [perm_rank_comp, Equiv.swap_apply_left] using this.symm
  have hE2 : ∀ a b, ∫ ω, (permRank (fun i => Z i ω) a : ℝ) * permRank (fun i => Z i ω) a ∂μ =
      ∫ ω, (permRank (fun i => Z i ω) b : ℝ) * permRank (fun i => Z i ω) b ∂μ := by
    intro a b
    have := perm_exch_integral h hZ (Equiv.swap a b) ((hRz a).mul (hRz a))
    simpa only [Pi.mul_apply, perm_rank_comp, Equiv.swap_apply_left] using this.symm
  have hE3 : ∀ a b c, b ≠ a → c ≠ a →
      ∫ ω, (permRank (fun i => Z i ω) a : ℝ) * permRank (fun i => Z i ω) b ∂μ =
        ∫ ω, (permRank (fun i => Z i ω) a : ℝ) * permRank (fun i => Z i ω) c ∂μ := by
    intro a b c hb hc
    have := perm_exch_integral h hZ (Equiv.swap b c) ((hRz a).mul (hRz b))
    simpa only [Pi.mul_apply, perm_rank_comp, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hb.symm hc.symm] using this.symm
  have hm1 : ∀ a, ∫ ω, (permRank (fun i => Z i ω) a : ℝ) ∂μ = (N + 1) / 2 := by
    intro a
    have hN : (N : ℝ) ≠ 0 := by
      have := a.pos
      positivity
    have h1 : ∑ i, ∫ ω, (permRank (fun i => Z i ω) i : ℝ) ∂μ = N * (N + 1) / 2 := by
      rw [← integral_finsetSum _ fun i _ => hint1 i,
        integral_congr_ae (g := fun _ => (N * (N + 1) / 2 : ℝ))
          (hinj.mono fun ω hω => (perm_sum_ranks hω).1),
        integral_const, probReal_univ, one_smul]
    rw [sum_congr rfl fun i _ => hE1 i a, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    refine mul_left_cancel₀ hN (h1.trans ?_)
    ring
  have hm2 : ∀ a, ∫ ω, (permRank (fun i => Z i ω) a : ℝ) * permRank (fun i => Z i ω) a ∂μ =
      (N + 1) * (2 * N + 1) / 6 := by
    intro a
    have hN : (N : ℝ) ≠ 0 := by
      have := a.pos
      positivity
    have h1 : ∑ i, ∫ ω, (permRank (fun i => Z i ω) i : ℝ) * permRank (fun i => Z i ω) i ∂μ =
        N * (N + 1) * (2 * N + 1) / 6 := by
      rw [← integral_finsetSum _ fun i _ => hint2 i i,
        integral_congr_ae (g := fun _ => (N * (N + 1) * (2 * N + 1) / 6 : ℝ))
          (hinj.mono fun ω hω => by
            rw [← (perm_sum_ranks hω).2]
            exact sum_congr rfl fun i _ => (sq _).symm),
        integral_const, probReal_univ, one_smul]
    rw [sum_congr rfl fun i _ => hE2 i a, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    refine mul_left_cancel₀ hN (h1.trans ?_)
    ring
  refine ⟨hm1, hm2, fun a b hab => ?_⟩
  have h1 : ∑ i, ∫ ω, (permRank (fun i => Z i ω) a : ℝ) * permRank (fun i => Z i ω) i ∂μ =
      N * (N + 1) / 2 * ((N + 1) / 2) := by
    rw [← integral_finsetSum _ fun i _ => hint2 a i, ← hm1 a, ← integral_const_mul]
    refine integral_congr_ae (hinj.mono fun ω hω => ?_)
    dsimp only
    rw [← mul_sum, (perm_sum_ranks hω).1, mul_comm]
  rw [← add_sum_erase _ _ (mem_univ a), hm2 a,
    sum_congr rfl fun i hi => hE3 a i b (ne_of_mem_erase hi) hab.symm, sum_const,
    card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub a.pos, Nat.cast_one] at h1
  have hN : (N : ℝ) - 1 ≠ 0 := by
    have h2 : 1 < N := by
      have h3 := a.isLt
      have h4 := b.isLt
      have h5 : a.val ≠ b.val := fun e => hab (Fin.ext e)
      omega
    have : (1 : ℝ) < N := by exact_mod_cast h2
    linarith
  refine mul_left_cancel₀ hN ?_
  linear_combination h1

end Exact

/-- Under `H_0`, `E W = n(N + 1)/2` and `Var W = m n (N + 1)/12`.

In Lean: `H_0` is used in the form that the `N = m + n` values are exchangeable and that each
two of them are equal with probability `0`, as for i.i.d. samples from a continuous law. The
first `m` values are the `X_i` and the last `n` are the `Y_j`. -/
@[book "prop:perm-rank-sum-moments"]
theorem perm_rank_sum_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {Z : Fin (m + n) → Ω → ℝ} (h : PermExchangeable μ Z)
    (hZ : ∀ i, Measurable (Z i)) (hne : ∀ i j, i ≠ j → μ {ω | Z i ω = Z j ω} = 0) :
    ∫ ω, (permRankSum (fun i => Z (Fin.castAdd n i) ω) (fun j => Z (Fin.natAdd m j) ω) : ℝ) ∂μ =
        n * (m + n + 1) / 2 ∧
      variance (fun ω =>
        (permRankSum (fun i => Z (Fin.castAdd n i) ω) (fun j => Z (Fin.natAdd m j) ω) : ℝ)) μ =
          m * n * (m + n + 1) / 12 := by
  obtain ⟨h1, h2, h3⟩ := perm_rank_moments h hZ hne
  push_cast at h1 h2 h3
  have hW : (fun ω =>
      (permRankSum (fun i => Z (Fin.castAdd n i) ω) (fun j => Z (Fin.natAdd m j) ω) : ℝ)) =
        fun ω => ∑ j, (permRank (fun i => Z i ω) (Fin.natAdd m j) : ℝ) := by
    ext ω
    have : Fin.append (fun i => Z (Fin.castAdd n i) ω) (fun j => Z (Fin.natAdd m j) ω) =
        fun i => Z i ω := Fin.append_castAdd_natAdd (f := fun i => Z i ω)
    rw [permRankSum, this]
    push_cast
    rfl
  have hZv : Measurable fun ω i => Z i ω := Measurable.of_eval hZ
  have hRm : ∀ a, Measurable fun ω => (permRank (fun i => Z i ω) a : ℝ) := fun a =>
    measurable_from_top.comp ((perm_rank_measurable a).comp hZv)
  have hRL : ∀ a, MemLp (fun ω => (permRank (fun i => Z i ω) a : ℝ)) 2 μ := fun a =>
    MemLp.of_bound (hRm a).aestronglyMeasurable ((m + n : ℕ) : ℝ) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast perm_rank_le _ a)
  have hE : ∫ ω, ∑ j, (permRank (fun i => Z i ω) (Fin.natAdd m j) : ℝ) ∂μ =
      n * (m + n + 1) / 2 := by
    rw [integral_finsetSum _ fun j _ => (hRL _).integrable one_le_two,
      sum_congr rfl fun j _ => h1 (Fin.natAdd m j), sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hW]
  refine ⟨hE, ?_⟩
  rw [variance_eq_sub (memLp_finsetSum _ fun j _ => hRL (Fin.natAdd m j)), hE]
  have hsq : ∫ ω, ((fun ω => ∑ j, (permRank (fun i => Z i ω) (Fin.natAdd m j) : ℝ)) ^ 2) ω ∂μ =
      ∑ j : Fin n, ∑ k : Fin n, if j = k then ((m : ℝ) + n + 1) * (2 * (m + n) + 1) / 6
        else ((m : ℝ) + n + 1) * (3 * (m + n) + 2) / 12 := by
    have he : ∀ ω, ((fun ω => ∑ j, (permRank (fun i => Z i ω) (Fin.natAdd m j) : ℝ)) ^ 2) ω =
        ∑ j, ∑ k, (permRank (fun i => Z i ω) (Fin.natAdd m j) : ℝ) *
          permRank (fun i => Z i ω) (Fin.natAdd m k) := by
      intro ω
      rw [Pi.pow_apply, sq, sum_mul_sum]
    have hi : ∀ j k : Fin n, Integrable (fun ω =>
        (permRank (fun i => Z i ω) (Fin.natAdd m j) : ℝ) *
          permRank (fun i => Z i ω) (Fin.natAdd m k)) μ := fun j k =>
      (hRL (Fin.natAdd m j)).integrable_mul (hRL (Fin.natAdd m k))
    simp only [he]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi j k]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hi j k]
    refine sum_congr rfl fun k _ => ?_
    by_cases hjk : j = k
    · rw [ite_eq_left hjk, ← hjk]
      exact h2 _
    · rw [ite_eq_right hjk]
      refine h3 _ _ fun e => hjk ?_
      have := congrArg Fin.val e
      simp only [Fin.val_natAdd] at this
      exact Fin.ext (by omega)
  have hsum : ∀ a b : ℝ, ∑ j : Fin n, ∑ k : Fin n, (if j = k then a else b) =
      n * a + n * (n - 1) * b := by
    intro a b
    have h4 : ∀ j k : Fin n, (if j = k then a else b) = b + if j = k then a - b else 0 := by
      intro j k
      split_ifs <;> ring
    simp only [h4, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_eq, mem_univ, ite_true]
    ring
  rw [hsq, hsum]
  ring

end

section

open ProbabilityTheory Filter
open scoped Topology

/-! ### The signed-rank statistic -/

section SignedRank

variable {n : ℕ}

/-- With no ties among the sizes, `W⁺` is the number of positive Walsh averages. -/
@[book "lem:perm-walsh"]
theorem perm_walsh {x : Fin n → ℝ} (hx : Function.Injective fun i => |x i|) :
    permSignedRank x =
      #(univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2 ∧ 0 < (x p.1 + x p.2) / 2) := by
  have h1 : permSignedRank x =
      #(univ.filter fun p : Fin n × Fin n => 0 < x p.1 ∧ |x p.2| ≤ |x p.1|) := by
    rw [permSignedRank, sum_filter, card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : 0 < x i
    · simp only [h, ite_true, true_and, permRank, card_filter]
    · simp only [h, ite_false, false_and, sum_const_zero]
  have hs : ∀ a b : Fin n, x (min a b) + x (max a b) = x a + x b := by
    intro a b
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  rw [h1]
  refine card_bij (fun p _ => (min p.1 p.2, max p.1 p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    obtain ⟨h2, h3⟩ := (mem_filter.1 hp).2
    refine mem_filter.2 ⟨mem_univ _, min_le_max, ?_⟩
    dsimp only at h2 h3 ⊢
    rw [hs]
    by_cases hab : b = a
    · rw [hab]
      linarith
    · have h4 : |x b| < x a := by
        rw [abs_of_pos h2] at h3
        refine lt_of_le_of_ne h3 fun e => hab (hx ?_)
        change |x b| = |x a|
        rw [e, abs_of_pos h2]
      have h5 := neg_abs_le (x b)
      linarith
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq he
    have h2 := (mem_filter.1 hp).2.2
    have h3 := (mem_filter.1 hq).2.2
    dsimp only at h2 h3
    have he1 : min a b = min c d := congrArg Prod.fst he
    have he2 : max a b = max c d := congrArg Prod.snd he
    rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
    · rw [min_eq_left hab, min_eq_left hcd] at he1
      rw [max_eq_right hab, max_eq_right hcd] at he2
      rw [he1, he2]
    · rw [min_eq_left hab, min_eq_right hcd] at he1
      rw [max_eq_right hab, max_eq_left hcd] at he2
      rw [← he1, ← he2] at h3
      have : a = b := hx (le_antisymm h3 h2)
      rw [← he1, ← he2, this]
    · rw [min_eq_right hab, min_eq_left hcd] at he1
      rw [max_eq_left hab, max_eq_right hcd] at he2
      rw [← he1, ← he2] at h3
      have : a = b := hx (le_antisymm h3 h2)
      rw [← he1, ← he2, this]
    · rw [min_eq_right hab, min_eq_right hcd] at he1
      rw [max_eq_left hab, max_eq_left hcd] at he2
      rw [he1, he2]
  · rintro ⟨a, b⟩ hq
    obtain ⟨h2, h3⟩ := (mem_filter.1 hq).2
    dsimp only at h2 h3
    have hpos : ∀ c d : Fin n, 0 < x c + x d → |x d| ≤ |x c| → 0 < x c := by
      intro c d hcd hle
      by_contra hneg
      rw [abs_of_nonpos (not_lt.1 hneg)] at hle
      have := le_abs_self (x d)
      linarith
    rcases le_total |x b| |x a| with h | h
    · refine ⟨(a, b), mem_filter.2 ⟨mem_univ _, hpos a b (by linarith) h, h⟩, ?_⟩
      dsimp only
      rw [min_eq_left h2, max_eq_right h2]
    · refine ⟨(b, a), mem_filter.2 ⟨mem_univ _, hpos b a (by linarith) h, h⟩, ?_⟩
      dsimp only
      rw [min_eq_right h2, max_eq_left h2]

/-- The data `x` with the signs of some values changed. -/
def permFlip (ε : Fin n → Bool) (x : Fin n → ℝ) (i : Fin n) : ℝ := if ε i then x i else -x i

/-- The value `∑ k b_k` for the coins `b_1, ..., b_n`. -/
def permCoinSum (b : Fin n → Bool) : ℕ := ∑ k : Fin n, if b k then k.val + 1 else 0

theorem perm_signed_rank_flip {x : Fin n → ℝ} (h0 : ∀ i, x i ≠ 0)
    (hx : Function.Injective fun i => |x i|) :
    ∃ Φ : (Fin n → Bool) ≃ (Fin n → Bool), ∀ ε,
      permSignedRank (permFlip ε x) = permCoinSum (Φ ε) := by
  obtain ⟨ρ, hρ⟩ := perm_rank_equiv hx
  set s : Fin n → Bool := fun i => decide (0 < x i) with hs
  have hb : ∀ a b : Bool, ((a == b) == b) = a := by decide
  refine ⟨⟨fun ε k => ε (ρ.symm k) == s (ρ.symm k), fun b i => b (ρ i) == s i, fun ε => ?_,
    fun b => ?_⟩, fun ε => ?_⟩
  · ext1 i
    simp only [Equiv.symm_apply_apply, hb]
  · ext1 k
    simp only [Equiv.apply_symm_apply, hb]
  · have habs : (fun j => |permFlip ε x j|) = fun j => |x j| := by
      ext j
      rw [permFlip]
      split_ifs
      · rfl
      · exact abs_neg _
    rw [permSignedRank, permCoinSum, sum_filter, habs]
    refine Fintype.sum_equiv ρ _ _ fun i => ?_
    have hiff : 0 < permFlip ε x i ↔ (ε i == s i) = true := by
      rcases lt_or_gt_of_ne (h0 i) with h | h
      · have h2 : ¬0 < x i := not_lt.2 h.le
        cases he : ε i <;> simp [permFlip, he, hs, h2, h]
      · cases he : ε i <;> simp [permFlip, he, hs, h, h.le]
    simp only [Equiv.coe_fn_mk, Equiv.symm_apply_apply, hρ i, hiff]

theorem perm_signed_rank_measurable :
    Measurable fun x : Fin n → ℝ => permSignedRank x := by
  simp only [permSignedRank, sum_filter]
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i)) ?_
    measurable_const
  exact (perm_rank_measurable i).comp
    (Measurable.of_eval fun j => continuous_abs.measurable.comp (measurable_pi_apply j))

theorem perm_signed_rank_le (x : Fin n → ℝ) : permSignedRank x ≤ n * n := by
  refine (sum_le_card_nsmul _ _ n fun i _ => perm_rank_le _ i).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right n ((card_filter_le _ _).trans (by simp))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Fin n → Ω → ℝ} {ν : Measure ℝ} [NullSingletonClass ν]

theorem perm_abs_injective (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, μ.map (X i) = ν) :
    ∀ᵐ ω ∂μ, (∀ i, X i ω ≠ 0) ∧ Function.Injective fun i => |X i ω| := by
  have habs : Measurable fun x : ℝ => |x| := continuous_abs.measurable
  have hna : NullSingletonClass (ν.map fun x : ℝ => |x|) := by
    refine ⟨fun a => ?_⟩
    rw [Measure.map_apply habs (measurableSet_singleton a)]
    refine measure_mono_null (t := {a, -a}) (fun y hy => ?_) ((Set.toFinite _).measure_zero ν)
    exact eq_or_eq_neg_of_abs_eq hy
  have h1 := perm_iid_ties (ν := ν.map fun x : ℝ => |x|) (Z := fun i ω => |X i ω|)
    (fun i => habs.comp (hX i)) (hind.comp (fun _ x => |x|) fun _ => habs) fun i => by
      rw [← hid i, Measure.map_map habs (hX i)]
      rfl
  have h2 : ∀ i, ∀ᵐ ω ∂μ, X i ω ≠ 0 := by
    intro i
    have h3 : μ (X i ⁻¹' {0}) = 0 := by
      rw [← Measure.map_apply (hX i) (measurableSet_singleton 0), hid i, measure_singleton]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with ω hω
    exact hω
  filter_upwards [ae_all_iff.2 h2, perm_ae_injective h1] with ω h3 h4
  exact ⟨h3, h4⟩

omit [NullSingletonClass ν] in
theorem perm_flip_integral (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, μ.map (X i) = ν) (hsym : ν.map (fun x => -x) = ν) (ε : Fin n → Bool)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) :
    ∫ ω, f (permFlip ε fun i => X i ω) ∂μ = ∫ ω, f (fun i => X i ω) ∂μ := by
  set φ : Fin n → ℝ → ℝ := fun i x => if ε i then x else -x with hφ
  have hφm : ∀ i, Measurable (φ i) := by
    intro i
    cases h : ε i
    · simp only [hφ, h, Bool.false_eq_true, ite_false]
      exact measurable_neg
    · simp only [hφ, h, ite_true]
      exact measurable_id
  have hYm : ∀ i, Measurable fun ω => φ i (X i ω) := fun i => (hφm i).comp (hX i)
  have hYi : iIndepFun (fun i ω => φ i (X i ω)) μ := hind.comp φ hφm
  have hYl : ∀ i, μ.map (fun ω => φ i (X i ω)) = ν := by
    intro i
    have h1 : (ν.map (φ i)) = ν := by
      cases h : ε i
      · simp only [hφ, h, Bool.false_eq_true, ite_false]
        exact hsym
      · simp only [hφ, h, ite_true]
        exact Measure.map_id
    calc μ.map (fun ω => φ i (X i ω)) = (μ.map (X i)).map (φ i) :=
          (Measure.map_map (hφm i) (hX i)).symm
      _ = ν := by rw [hid i, h1]
  have hmap : μ.map (fun ω i => φ i (X i ω)) = μ.map (fun ω i => X i ω) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (hYm i).aemeasurable).1 hYi,
      (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable).1 hind]
    simp only [hYl, hid]
  have e1 := integral_map (μ := μ) (Measurable.of_eval hYm).aemeasurable
    hf.aestronglyMeasurable
  have e2 := integral_map (μ := μ) (Measurable.of_eval hX).aemeasurable
    hf.aestronglyMeasurable
  rw [hmap, e2] at e1
  exact e1.symm

/-- The mean of a function of the signed-rank statistic is its mean over the `2^n` outcomes of
`n` fair coins. -/
theorem perm_signed_rank_average (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, μ.map (X i) = ν) (hsym : ν.map (fun x => -x) = ν) (g : ℕ → ℝ) :
    ∫ ω, g (permSignedRank fun i => X i ω) ∂μ =
      (∑ b : Fin n → Bool, g (permCoinSum b)) / 2 ^ n := by
  have hgm : Measurable fun x : Fin n → ℝ => g (permSignedRank x) :=
    measurable_from_top.comp perm_signed_rank_measurable
  have hbound : ∀ x : Fin n → ℝ, ‖g (permSignedRank x)‖ ≤ ∑ w ∈ range (n * n + 1), ‖g w‖ :=
    fun x => single_le_sum (f := fun w => ‖g w‖) (fun w _ => norm_nonneg _)
      (mem_range.2 (Nat.lt_succ_of_le (perm_signed_rank_le x)))
  have hflipm : ∀ ε : Fin n → Bool, Measurable fun ω => permFlip ε fun i => X i ω := by
    intro ε
    refine Measurable.of_eval fun i => ?_
    simp only [permFlip]
    split_ifs
    · exact hX i
    · exact (hX i).neg
  have hint : ∀ ε : Fin n → Bool,
      Integrable (fun ω => g (permSignedRank (permFlip ε fun i => X i ω))) μ := fun ε =>
    Integrable.of_bound (hgm.comp (hflipm ε)).aestronglyMeasurable _
      (ae_of_all _ fun ω => hbound _)
  have h1 : ∑ ε : Fin n → Bool, ∫ ω, g (permSignedRank (permFlip ε fun i => X i ω)) ∂μ =
      ∑ b : Fin n → Bool, g (permCoinSum b) := by
    rw [← integral_finsetSum _ fun ε _ => hint ε,
      integral_congr_ae (g := fun _ => ∑ b : Fin n → Bool, g (permCoinSum b)) ?_, integral_const,
      probReal_univ, one_smul]
    filter_upwards [perm_abs_injective hX hind hid] with ω hω
    obtain ⟨Φ, hΦ⟩ := perm_signed_rank_flip hω.1 hω.2
    rw [← Equiv.sum_comp Φ fun b => g (permCoinSum b)]
    exact sum_congr rfl fun ε _ => by rw [hΦ ε]
  rw [sum_congr rfl fun ε _ => perm_flip_integral hX hind hid hsym ε hgm, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1
  rw [eq_div_iff (by positivity), mul_comm]
  exact h1

theorem perm_coin_total (n : ℕ) : ∑ k : Fin n, (k.val + 1) = n * (n + 1) / 2 := by
  have h : ∀ m : ℕ, (∑ k ∈ range m, (k + 1)) * 2 = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, add_mul, ih]
      ring
  rw [Fin.sum_univ_eq_sum_range (fun k => k + 1) n, ← h n, Nat.mul_div_cancel _ two_pos]

theorem perm_coin_not (b : Fin n → Bool) :
    permCoinSum b + permCoinSum (fun k => !b k) = n * (n + 1) / 2 := by
  rw [permCoinSum, permCoinSum, ← sum_add_distrib, ← perm_coin_total]
  refine sum_congr rfl fun k _ => ?_
  cases b k <;> simp

/-- Under `H_0`, `W⁺` has the law of `∑ k B_k`, where `B_1, ..., B_n` are independent Bernoulli
variables with the parameter `1/2`. Its probability generating function is
`E z^{W⁺} = 2^{-n} ∏ (1 + z^k)`, and its law is symmetric about `n(n + 1)/4`.

In Lean: `H_0` says that the `X_i` are independent with one law `ν`, with no atoms and
symmetric about `0`. Each of the `2^n` values `b` of `(B_1, ..., B_n)` has the chance `2^{-n}`,
so the first part counts the `b` with `∑ k b_k = w`. -/
@[book "thm:perm-signed-rank-null"]
theorem perm_signed_rank_null (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, μ.map (X i) = ν) (hsym : ν.map (fun x => -x) = ν) :
    (∀ w : ℕ, μ.real {ω | permSignedRank (fun i => X i ω) = w} =
      #(univ.filter fun b : Fin n → Bool =>
        ∑ k : Fin n, (if b k then k.val + 1 else 0) = w) / 2 ^ n) ∧
    (∀ z : ℝ, ∫ ω, z ^ permSignedRank (fun i => X i ω) ∂μ =
      (∏ k : Fin n, (1 + z ^ (k.val + 1))) / 2 ^ n) ∧
    ∀ w ≤ n * (n + 1) / 2, μ.real {ω | permSignedRank (fun i => X i ω) = w} =
      μ.real {ω | permSignedRank (fun i => X i ω) = n * (n + 1) / 2 - w} := by
  have hlaw : ∀ w : ℕ, μ.real {ω | permSignedRank (fun i => X i ω) = w} =
      #(univ.filter fun b : Fin n → Bool => permCoinSum b = w) / 2 ^ n := by
    intro w
    have h1 := perm_signed_rank_average hX hind hid hsym fun v => if v = w then 1 else 0
    have h2 : MeasurableSet {ω | permSignedRank (fun i => X i ω) = w} :=
      (perm_signed_rank_measurable.comp (Measurable.of_eval hX)) (measurableSet_singleton w)
    rw [card_filter]
    push_cast
    rw [← h1, ← integral_indicator_one h2]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  refine ⟨hlaw, fun z => ?_, fun w hw => ?_⟩
  · rw [perm_signed_rank_average hX hind hid hsym fun v => z ^ v]
    congr 1
    have h3 : ∀ k : Fin n, 1 + z ^ (k.val + 1) =
        ∑ b : Bool, z ^ (if b then k.val + 1 else 0) := by
      intro k
      rw [Fintype.sum_bool]
      simp [add_comm]
    simp only [h3]
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun b _ => ?_
    rw [permCoinSum, prod_pow_eq_pow_sum]
  · rw [hlaw, hlaw]
    congr 2
    rw [card_filter, card_filter]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.boolNot) _ _ fun b => ?_
    have h4 := perm_coin_not b
    have h5 : ((Equiv.piCongrRight fun _ : Fin n => Equiv.boolNot) b) = fun k => !b k := rfl
    rw [h5]
    have h6 : permCoinSum b = w ↔ permCoinSum (fun k => !b k) = n * (n + 1) / 2 - w := by omega
    simp only [h6]

/-- The sign of the coin `k`. -/
def permSign (k : Fin n) (b : Fin n → Bool) : ℝ := if b k then 1 else -1

theorem perm_sign_flip (k : Fin n) (f : (Fin n → Bool) → ℝ)
    (hf : ∀ b, f (Function.update b k (!b k)) = -f b) : ∑ b, f b = 0 := by
  have hinv : Function.Involutive fun b : Fin n → Bool => Function.update b k (!b k) := by
    intro b
    simp
  have h1 : ∑ b, f (Function.update b k (!b k)) = ∑ b, f b :=
    Equiv.sum_comp (Function.Involutive.toPerm _ hinv) f
  have h2 : ∑ b, f (Function.update b k (!b k)) = -∑ b, f b := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun b _ => hf b
  linarith

theorem perm_coin_moments (n : ℕ) :
    (∑ b : Fin n → Bool, (permCoinSum b : ℝ)) / 2 ^ n = (n : ℝ) * (n + 1) / 4 ∧
      (∑ b : Fin n → Bool, ((permCoinSum b : ℝ) - n * (n + 1) / 4) ^ 2) / 2 ^ n =
        (n : ℝ) * (n + 1) * (2 * n + 1) / 24 := by
  have hcard : (∑ _b : Fin n → Bool, (1 : ℝ)) = 2 ^ n := by
    simp
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hS1 : ∀ k : Fin n, ∑ b, permSign k b = 0 := fun k =>
    perm_sign_flip k _ fun b => by cases h : b k <;> simp [permSign, h]
  have hS2 : ∀ k l : Fin n, ∑ b, permSign k b * permSign l b = if k = l then 2 ^ n else 0 := by
    intro k l
    by_cases hkl : k = l
    · rw [ite_eq_left hkl, ← hkl, ← hcard]
      refine sum_congr rfl fun b _ => ?_
      cases h : b k <;> simp [permSign, h]
    · rw [ite_eq_right hkl]
      refine perm_sign_flip k _ fun b => ?_
      have h1 : permSign l (Function.update b k (!b k)) = permSign l b := by
        rw [permSign, permSign, Function.update_of_ne (Ne.symm hkl)]
      have h2 : permSign k (Function.update b k (!b k)) = -permSign k b := by
        cases h : b k <;> simp [permSign, h]
      rw [h1, h2, neg_mul]
  have hpow : ∀ m : ℕ, ∑ k ∈ range m, ((k : ℝ) + 1) = (m : ℝ) * (m + 1) / 2 ∧
      ∑ k ∈ range m, ((k : ℝ) + 1) ^ 2 = (m : ℝ) * (m + 1) * (2 * m + 1) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, ih.1, ih.2]
      push_cast
      constructor <;> ring
  have hp1 := (hpow n).1
  have hp2 := (hpow n).2
  rw [sum_range] at hp1 hp2
  have hS : ∀ b : Fin n → Bool, (permCoinSum b : ℝ) - n * (n + 1) / 4 =
      ∑ k : Fin n, permSign k b * (((k.val : ℝ) + 1) / 2) := by
    intro b
    have h1 : (permCoinSum b : ℝ) - ∑ k : Fin n, ((k.val : ℝ) + 1) / 2 =
        ∑ k : Fin n, permSign k b * (((k.val : ℝ) + 1) / 2) := by
      rw [permCoinSum]
      push_cast
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      cases h : b k
      · simp only [permSign, h, Bool.false_eq_true, ite_false]
        ring
      · simp only [permSign, h, ite_true]
        ring
    rw [← sum_div, hp1] at h1
    rw [← h1]
    ring
  constructor
  · have h1 : ∑ b : Fin n → Bool, ((permCoinSum b : ℝ) - n * (n + 1) / 4) = 0 := by
      simp only [hS]
      rw [sum_comm]
      refine sum_eq_zero fun k _ => ?_
      rw [← sum_mul, hS1 k, zero_mul]
    rw [sum_sub_distrib, sub_eq_zero] at h1
    rw [h1, div_eq_iff h2n, ← hcard, mul_sum]
    exact sum_congr rfl fun b _ => (mul_one _).symm
  · have h1 : ∑ b : Fin n → Bool, ((permCoinSum b : ℝ) - n * (n + 1) / 4) ^ 2 =
        ∑ k : Fin n, 2 ^ n * (((k.val : ℝ) + 1) / 2) ^ 2 := by
      have h2 : ∀ b : Fin n → Bool, ((permCoinSum b : ℝ) - n * (n + 1) / 4) ^ 2 =
          ∑ k : Fin n, ∑ l : Fin n, permSign k b * permSign l b *
            (((k.val : ℝ) + 1) / 2 * (((l.val : ℝ) + 1) / 2)) := by
        intro b
        rw [hS b, sq, sum_mul_sum]
        exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
      simp only [h2]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      simp only [← sum_mul, hS2, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
      ring
    rw [h1, ← mul_sum, mul_div_cancel_left₀ _ h2n]
    simp only [div_pow]
    rw [← sum_div, hp2]
    ring

/-- Under `H_0`, `E W⁺ = n(n + 1)/4` and `Var W⁺ = n(n + 1)(2n + 1)/24`.

In Lean: `H_0` says that the `X_i` are independent with one law `ν`, with no atoms and
symmetric about `0`. -/
@[book "prop:perm-signed-rank-moments"]
theorem perm_signed_rank_moments (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, μ.map (X i) = ν) (hsym : ν.map (fun x => -x) = ν) :
    μ[fun ω => (permSignedRank (fun i => X i ω) : ℝ)] = (n : ℝ) * (n + 1) / 4 ∧
      variance (fun ω => (permSignedRank (fun i => X i ω) : ℝ)) μ =
        (n : ℝ) * (n + 1) * (2 * n + 1) / 24 := by
  have hm : ∫ ω, (permSignedRank (fun i => X i ω) : ℝ) ∂μ = (n : ℝ) * (n + 1) / 4 := by
    rw [perm_signed_rank_average hX hind hid hsym fun w => (w : ℝ)]
    exact (perm_coin_moments n).1
  refine ⟨hm, ?_⟩
  have hWm : Measurable fun ω => (permSignedRank (fun i => X i ω) : ℝ) :=
    measurable_from_top.comp (perm_signed_rank_measurable.comp (Measurable.of_eval hX))
  rw [variance_eq_integral hWm.aemeasurable, hm,
    perm_signed_rank_average hX hind hid hsym fun w => ((w : ℝ) - n * (n + 1) / 4) ^ 2]
  exact (perm_coin_moments n).2

end SignedRank

/-! ### An interval for the median -/

/-- Let `X_1, ..., X_n` be an i.i.d. sample from a continuous law with median `m`, let
`K ∼ Bin(n, 1/2)`, and let `1 ≤ k ≤ n/2`. Then
`P(X_(k) ≤ m ≤ X_(n+1-k)) = 1 - 2 P(K ≤ k - 1)`.

In Lean: `k + 1` in place of `k`, since the order statistics are counted from `0`. The law has
no atoms, and `m` is a median when `P(X_i ≤ m) = 1/2`. -/
@[book "prop:perm-sign-interval"]
theorem perm_sign_interval {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) {m : ℝ} (hm : ∀ i, μ.real (X i ⁻¹' Set.Iic m) = 1 / 2)
    (hna : ∀ i, μ (X i ⁻¹' {m}) = 0) {k : ℕ} (hk : 2 * (k + 1) ≤ n) :
    μ.real {ω | descOrderStat X ⟨k, by omega⟩ ω ≤ m ∧
      m ≤ descOrderStat X ⟨n - (k + 1), by omega⟩ ω} =
        1 - 2 * ∑ j ∈ range (k + 1), (n.choose j : ℝ) * (1 / 2) ^ j * (1 - 1 / 2) ^ (n - j) := by
  set f : ℕ → ℝ := fun j => (n.choose j : ℝ) * (1 / 2) ^ j * (1 - 1 / 2) ^ (n - j) with hf
  have hae : {ω | descOrderStat X ⟨k, by omega⟩ ω ≤ m ∧
      m ≤ descOrderStat X ⟨n - (k + 1), by omega⟩ ω} =ᵐ[μ]
        {ω | #(univ.filter fun i => X i ω ∈ Set.Iic m) ∈ Icc (k + 1) (n - (k + 1))} := by
    have h1 : ∀ i, ∀ᵐ ω ∂μ, X i ω ≠ m := fun i => by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hna i)] with ω hω
      exact hω
    filter_upwards [ae_all_iff.2 h1] with ω hω
    have h2 : m ≤ descOrderStat X ⟨n - (k + 1), by omega⟩ ω ↔
        ¬descOrderStat X ⟨n - (k + 1), by omega⟩ ω ≤ m := by
      rw [not_le]
      exact ⟨fun h => lt_of_le_of_ne h (Ne.symm (hω _)), le_of_lt⟩
    rw [h2, desc_order_le_iff, desc_order_le_iff, mem_Icc]
    dsimp only
    omega
  rw [measureReal_congr hae, desc_count_law_sum hX hind measurableSet_Iic hm]
  have htot : ∑ j ∈ range (n + 1), f j = 1 := by
    have h1 := add_pow (1 / 2 : ℝ) (1 - 1 / 2) n
    rw [add_sub_cancel, one_pow] at h1
    rw [h1]
    exact sum_congr rfl fun j _ => by rw [hf]; ring
  have hhigh : ∑ j ∈ Ico (n - (k + 1) + 1) (n + 1), f j = ∑ j ∈ range (k + 1), f j := by
    refine sum_nbij' (fun j => n - j) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_Ico] at hj
      rw [mem_range]
      omega
    · intro j hj
      rw [mem_range] at hj
      rw [mem_Ico]
      omega
    · intro j hj
      rw [mem_Ico] at hj
      omega
    · intro j hj
      rw [mem_range] at hj
      omega
    · intro j hj
      rw [mem_Ico] at hj
      have h1 : j ≤ n := by omega
      have h2 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      simp only [hf, h2]
      rw [Nat.choose_symm h1, Nat.sub_sub_self h1]
      ring
  have hsplit : ∑ j ∈ range (n + 1), f j = ∑ j ∈ range (k + 1), f j +
      ∑ j ∈ Icc (k + 1) (n - (k + 1)), f j + ∑ j ∈ Ico (n - (k + 1) + 1) (n + 1), f j := by
    have h3 : Icc (k + 1) (n - (k + 1)) = Ico (k + 1) (n - (k + 1) + 1) := by
      ext j
      simp only [mem_Icc, mem_Ico]
      omega
    rw [h3, range_eq_Ico, range_eq_Ico, sum_Ico_consecutive f (Nat.zero_le _) (by omega),
      sum_Ico_consecutive f (Nat.zero_le _) (by omega)]
  rw [htot, hhigh] at hsplit
  change ∑ j ∈ Icc (k + 1) (n - (k + 1)), f j = 1 - 2 * ∑ j ∈ range (k + 1), f j
  linarith

end

section

open ProbabilityTheory

/-! ### The statistic of Kolmogorov and Smirnov -/

section KolmogorovSmirnov

variable {n : ℕ}

/-- The number `max_i max(i/n - u_(i), u_(i) - (i - 1)/n)` for the sorted values
`u_(1) ≤ ⋯ ≤ u_(n)` of `u`. The index `i : Fin n` counts from `0`. -/
def permKsMax (u : Fin n → ℝ) : ℝ :=
  ⨆ i : Fin n, max (((i.val : ℝ) + 1) / n - descSort u i) (descSort u i - (i.val : ℝ) / n)

theorem perm_ks_ecdf_mem (x : Fin n → ℝ) (t : ℝ) : descEcdf x t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  refine div_le_one_of_le₀ (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  exact (card_filter_le _ _).trans (by simp)

theorem perm_sort_comp {F : ℝ → ℝ} (hF : Monotone F) (x : Fin n → ℝ) (i : Fin n) :
    descSort (fun j => F (x j)) i = F (descSort x i) := by
  have h := (Tuple.comp_sort_eq_comp_iff_monotone (f := fun j => F (x j))
    (σ := Tuple.sort x)).2 (hF.comp (descSort_monotone x))
  exact (congrFun h i).symm

/-- The formula for `D_n` for one sample. -/
theorem perm_ks_formula (hn : 0 < n) {F : ℝ → ℝ} (hF : Monotone F) (hFc : Continuous F)
    (hF0 : ∀ t, F t ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → ℝ) :
    permKs x F = permKsMax fun i => F (x i) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hs := descSort_monotone x
  have hE : ∀ t, descEcdf x t = (#(univ.filter fun i => descSort x i ≤ t) : ℝ) / n := fun t => by
    rw [descEcdf, desc_count_sort]
  have hb : BddAbove (Set.range fun t => |descEcdf x t - F t|) :=
    ⟨1, Set.forall_mem_range.2 fun t => abs_sub_le_iff.2
      ⟨by linarith [(perm_ks_ecdf_mem x t).2, (hF0 t).1],
        by linarith [(perm_ks_ecdf_mem x t).1, (hF0 t).2]⟩⟩
  have hb' : BddAbove (Set.range fun i : Fin n => max (((i.val : ℝ) + 1) / n - F (descSort x i))
      (F (descSort x i) - (i.val : ℝ) / n)) := Set.finite_range _ |>.bddAbove
  rw [permKs, permKsMax]
  simp only [perm_sort_comp hF]
  refine le_antisymm (ciSup_le fun t => ?_) (ciSup_le fun i => max_le ?_ ?_)
  · obtain ⟨k, hk⟩ : ∃ k, k = #(univ.filter fun i => descSort x i ≤ t) := ⟨_, rfl⟩
    have hkn : k ≤ n := by
      rw [hk]
      exact (card_filter_le _ _).trans (by simp)
    have hc : ∀ i : Fin n, i.val + 1 ≤ k ↔ descSort x i ≤ t := fun i => by
      rw [hk]
      exact desc_count_le_iff hs i t
    rw [hE, ← hk, abs_sub_le_iff]
    constructor
    · rcases Nat.eq_zero_or_pos k with h0 | h0
      · refine le_trans ?_ (le_ciSup_of_le hb' ⟨n - 1, by omega⟩ (le_max_left _ _))
        have h1 : ((n - 1 : ℕ) : ℝ) + 1 = n := by
          rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
        rw [h0, Nat.cast_zero, zero_div]
        change 0 - F t ≤ (((n - 1 : ℕ) : ℝ) + 1) / n - _
        rw [h1, div_self hn0.ne']
        linarith [(hF0 t).1, (hF0 (descSort x ⟨n - 1, by omega⟩)).2]
      · refine le_ciSup_of_le hb' ⟨k - 1, by omega⟩ ((?_ : _ ≤ _).trans (le_max_left _ _))
        have h1 : ((k - 1 : ℕ) : ℝ) + 1 = k := by
          rw [Nat.cast_sub h0, Nat.cast_one, sub_add_cancel]
        change _ ≤ (((k - 1 : ℕ) : ℝ) + 1) / n - _
        rw [h1]
        exact sub_le_sub_left (hF ((hc ⟨k - 1, by omega⟩).1 (by simp; omega))) _
    · rcases Nat.lt_or_ge k n with h0 | h0
      · refine le_ciSup_of_le hb' ⟨k, h0⟩ ((?_ : _ ≤ _).trans (le_max_right _ _))
        refine sub_le_sub_right (hF (not_le.1 fun h1 => ?_).le) _
        have h2 := (hc ⟨k, h0⟩).2 h1
        simp at h2
      · refine le_trans ?_ (le_ciSup_of_le hb' ⟨0, hn⟩ (le_max_right _ _))
        have h1 : k = n := le_antisymm hkn h0
        rw [h1, div_self hn0.ne', Nat.cast_zero, zero_div]
        linarith [(hF0 t).2, (hF0 (descSort x ⟨0, hn⟩)).1]
  · refine le_ciSup_of_le hb (descSort x i) (le_trans ?_ (le_abs_self _))
    rw [hE]
    refine sub_le_sub_right (div_le_div_of_nonneg_right ?_ hn0.le) _
    exact_mod_cast (desc_count_le_iff hs i (descSort x i)).2 le_rfl
  · have h1 : ∀ t < descSort x i, F t - (i.val : ℝ) / n ≤ ⨆ t, |descEcdf x t - F t| :=
      fun t ht => by
        refine le_ciSup_of_le hb t (le_trans ?_ (neg_le_abs _))
        rw [hE, neg_sub]
        refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ hn0.le) _
        have h2 := mt (desc_count_le_iff hs i t).1 (not_le.2 ht)
        exact_mod_cast Nat.lt_succ_iff.1 (not_le.1 h2)
    have h2 : Filter.Tendsto (fun t => F t - (i.val : ℝ) / n)
        (nhdsWithin (descSort x i) (Set.Iio (descSort x i)))
          (nhds (F (descSort x i) - (i.val : ℝ) / n)) :=
      (hFc.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto h2 (eventually_nhdsWithin_of_forall h1)

theorem perm_ks_max_measurable : Measurable (permKsMax (n := n)) := by
  have hs : ∀ i, Measurable fun u : Fin n → ℝ => descSort u i := fun i => by
    refine measurable_of_Iic fun t => ?_
    have e : (fun u : Fin n → ℝ => descSort u i) ⁻¹' Set.Iic t =
        {u | i.val + 1 ≤ ∑ j, if u j ≤ t then 1 else 0} := by
      ext u
      rw [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, ← card_filter, ← desc_count_sort]
      exact (desc_count_le_iff (descSort_monotone u) i t).symm
    rw [e]
    refine measurableSet_le measurable_const (Finset.measurable_fun_sum _ fun j _ => ?_)
    exact Measurable.ite (measurableSet_le (measurable_pi_apply j) measurable_const)
      measurable_const measurable_const
  exact Measurable.iSup fun i => ((hs i).const_sub _).max ((hs i).sub_const _)

/-- For a law with the continuous distribution function `F`, the law of `F(X)` is the uniform law
on `[0, 1]`. -/
theorem perm_cdf_uniform (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hc : Continuous (cdf ν)) : ν.map (cdf ν) = volume.restrict (Set.Icc 0 1) := by
  have hm : Measurable (cdf ν) := hc.measurable
  have : IsProbabilityMeasure (ν.map (cdf ν)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  have hiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∃ a, cdf ν a = s := fun s hs => by
    obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds hs.1)).exists
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds hs.2)).exists
    exact mem_range_of_exists_le_of_exists_ge hc ⟨a, ha.le⟩ ⟨b, hb.le⟩
  rcases lt_or_ge t 0 with h0 | h0
  · have e1 : cdf ν ⁻¹' Set.Iic t = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      absurd (lt_of_le_of_lt hx h0) (not_lt.2 (cdf_nonneg ν x))
    have e2 : Set.Iic t ∩ Set.Icc 0 1 = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      absurd (lt_of_le_of_lt hx.1 h0) (not_lt.2 hx.2.1)
    rw [e1, e2, measure_empty, measure_empty]
  rcases le_or_gt 1 t with h1 | h1
  · have e1 : cdf ν ⁻¹' Set.Iic t = Set.univ :=
      Set.eq_univ_of_forall fun x => (cdf_le_one ν x).trans h1
    have e2 : Set.Iic t ∩ Set.Icc 0 1 = Set.Icc 0 1 :=
      Set.inter_eq_right.2 fun x hx => hx.2.trans h1
    rw [e1, e2, measure_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have e2 : Set.Iic t ∩ Set.Icc 0 1 = Set.Icc 0 t := by
    ext x
    exact ⟨fun hx => ⟨hx.2.1, hx.1⟩, fun hx => ⟨hx.2, hx.1, hx.2.trans h1.le⟩⟩
  rw [e2, Real.volume_Icc, sub_zero, ← ofReal_measureReal]
  congr 1
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun s hs => ?_) ?_
  · rcases le_or_gt 1 s with h2 | h2
    · exact measureReal_le_one.trans h2
    · obtain ⟨a, ha⟩ := hiv s ⟨h0.trans_lt hs, h2⟩
      rw [← ha, cdf_eq_real]
      refine measureReal_mono fun x hx => ?_
      by_contra h3
      have h4 := monotone_cdf ν (not_le.1 h3).le
      rw [ha] at h4
      exact absurd (h4.trans hx) (not_le.2 hs)
  · rcases h0.eq_or_lt with h2 | h2
    · rw [← h2]
      exact measureReal_nonneg
    · obtain ⟨a, ha⟩ := hiv t ⟨h2, h1⟩
      rw [← ha, cdf_eq_real]
      refine measureReal_mono fun x hx => ?_
      rw [Set.mem_preimage, Set.mem_Iic, ← cdf_eq_real]
      exact monotone_cdf ν hx

/-- Let `X_1, ..., X_n` be i.i.d. with a continuous distribution function `F₀`. Then
`D_n = max_i max(i/n - F₀(X_(i)), F₀(X_(i)) - (i - 1)/n)`, and `D_n` has the law of the same
expression with `F₀(X_(i))` replaced by the order statistics `U_(i)` of `n` i.i.d. uniform
variables on `[0, 1]`.

In Lean: `ν` is the law of `X_i`, `F₀` is its distribution function `cdf ν`, `n ≥ 1`, and `i`
counts from `0`. The function `permKsMax` is the expression in the order statistics of its
argument. The first part holds for each sample. -/
@[book "thm:perm-ks-distribution-free"]
theorem perm_ks_distribution_free {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hc : Continuous (cdf ν)) (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hl : ∀ i, μ.map (X i) = ν) {U : Fin n → Ω' → ℝ} (hU : ∀ i, Measurable (U i))
    (hindU : iIndepFun U μ') (hlU : ∀ i, μ'.map (U i) = volume.restrict (Set.Icc 0 1)) :
    (∀ ω, permKs (fun i => X i ω) (cdf ν) = ⨆ i : Fin n,
      max (((i.val : ℝ) + 1) / n - cdf ν (descOrderStat X i ω))
        (cdf ν (descOrderStat X i ω) - (i.val : ℝ) / n)) ∧
    μ.map (fun ω => permKs (fun i => X i ω) (cdf ν)) =
      μ'.map (fun ω => ⨆ i : Fin n, max (((i.val : ℝ) + 1) / n - descOrderStat U i ω)
        (descOrderStat U i ω - (i.val : ℝ) / n)) := by
  have hF := monotone_cdf ν
  have h1 : ∀ x : Fin n → ℝ, permKs x (cdf ν) = permKsMax fun i => cdf ν (x i) :=
    perm_ks_formula hn hF hc fun t => ⟨cdf_nonneg ν t, cdf_le_one ν t⟩
  refine ⟨fun ω => ?_, ?_⟩
  · rw [h1, permKsMax]
    simp only [perm_sort_comp hF]
    rfl
  · have hm : ∀ i, Measurable fun ω => cdf ν (X i ω) := fun i => hc.measurable.comp (hX i)
    have h2 : μ.map (fun ω i => cdf ν (X i ω)) = Measure.pi fun _ : Fin n =>
        volume.restrict (Set.Icc (0 : ℝ) 1) := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable).1
        (hind.comp (fun _ => cdf ν) fun _ => hc.measurable)]
      refine congrArg Measure.pi (funext fun i => ?_)
      rw [← perm_cdf_uniform ν hc]
      exact (Measure.map_map hc.measurable (hX i)).symm.trans (by rw [hl i])
    have h3 : μ'.map (fun ω i => U i ω) = Measure.pi fun _ : Fin n =>
        volume.restrict (Set.Icc (0 : ℝ) 1) := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (hU i).aemeasurable).1 hindU]
      exact congrArg Measure.pi (funext hlU)
    simp only [h1]
    have h4 := Measure.map_map (μ := μ) (perm_ks_max_measurable (n := n)) (measurable_pi_iff.2 hm)
    have h5 := Measure.map_map (μ := μ') (perm_ks_max_measurable (n := n)) (measurable_pi_iff.2 hU)
    rw [h2, ← h3, h5] at h4
    exact h4.symm

end KolmogorovSmirnov

/-! ### The bound of Hodges and Lehmann -/

section HodgesLehmann

theorem perm_indicator_integral {F F' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hc : Continuous F') :
    Integrable ((Set.Icc a b).indicator F') ∧
      ∫ x, (Set.Icc a b).indicator F' x = F b - F a := by
  refine ⟨(integrable_indicator_iff measurableSet_Icc).2 hc.continuousOn.integrableOn_Icc, ?_⟩
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    (hc.intervalIntegrable _ _)

/-- The density `(3/(20√5)) (5 - x²)` on `[-√5, √5]`, and `0` elsewhere. -/
def permHlDensity : ℝ → ℝ :=
  (Set.Icc (-√5) √5).indicator fun x => 3 / (20 * √5) * (5 - x ^ 2)

/-- For every density `f` with a finite variance `σ² > 0`,
`12 σ² (∫ f²)² ≥ 108/125 = 0.864`, with equality for `f(x) = (3/(20√5)) (5 - x²)` on
`[-√5, √5]` and `0` elsewhere.

In Lean: `m` is the mean and `v = σ²` is the variance of `f`. The square of `f` is integrable;
if it is not, then `∫ f² = ∞` and nothing is to be shown. The second part says that the function
`permHlDensity` is a density with the mean `0` and the variance `1`, and that it gives equality. -/
@[book "thm:perm-hodges-lehmann-bound"]
theorem perm_hodges_lehmann_bound :
    (∀ (f : ℝ → ℝ) (m v : ℝ), (∀ x, 0 ≤ f x) → Integrable f → ∫ x, f x = 1 →
      Integrable (fun x => (x - m) ^ 2 * f x) → ∫ x, x * f x = m →
      ∫ x, (x - m) ^ 2 * f x = v → 0 < v → Integrable (fun x => f x ^ 2) →
        108 / 125 ≤ 12 * v * (∫ x, f x ^ 2) ^ 2) ∧
    ((∀ x, 0 ≤ permHlDensity x) ∧ Integrable permHlDensity ∧ ∫ x, permHlDensity x = 1 ∧
      ∫ x, x * permHlDensity x = 0 ∧ ∫ x, (x - 0) ^ 2 * permHlDensity x = 1 ∧
      12 * 1 * (∫ x, permHlDensity x ^ 2) ^ 2 = 108 / 125) := by
  refine ⟨fun f m v h0 hi h1 hi2 _ hv hv0 hf2 => ?_, ?_⟩
  · obtain ⟨a, ha⟩ : ∃ a, a = √(5 * v) := ⟨_, rfl⟩
    have ha0 : 0 < a := by
      rw [ha]
      positivity
    have ha2 : a ^ 2 = 5 * v := by rw [ha, Real.sq_sqrt (by positivity)]
    obtain ⟨c, hc⟩ : ∃ c, c = 3 / (4 * a ^ 3) := ⟨_, rfl⟩
    have hc0 : 0 < c := by
      rw [hc]
      positivity
    have hq := perm_indicator_integral (a := m - a) (b := m + a) (by linarith)
      (F := fun x => c ^ 2 * (a ^ 4 * (x - m) - 2 / 3 * a ^ 2 * (x - m) ^ 3 + (x - m) ^ 5 / 5))
      (F' := fun x => c ^ 2 * (a ^ 2 - (x - m) ^ 2) ^ 2) (fun x => by
        have hx : HasDerivAt (fun x => x - m) 1 x := (hasDerivAt_id x).sub_const m
        have h3 := (((hx.const_mul (a ^ 4)).sub ((hx.pow 3).const_mul (2 / 3 * a ^ 2))).add
          ((hx.pow 5).div_const 5)).const_mul (c ^ 2)
        refine h3.congr_deriv ?_
        push_cast
        ring) (by fun_prop)
    have hp : ∀ x, 2 * c * (a ^ 2 * f x - (x - m) ^ 2 * f x) ≤ f x ^ 2 +
        (Set.Icc (m - a) (m + a)).indicator (fun x => c ^ 2 * (a ^ 2 - (x - m) ^ 2) ^ 2) x :=
      fun x => by
        by_cases hx : x ∈ Set.Icc (m - a) (m + a)
        · rw [Set.indicator_of_mem hx]
          nlinarith [sq_nonneg (f x - c * (a ^ 2 - (x - m) ^ 2))]
        · rw [Set.indicator_of_notMem hx, add_zero]
          have h3 : a ^ 2 ≤ (x - m) ^ 2 := by
            refine sq_le_sq' ?_ ?_ |>.trans_eq (sq_abs _)
            · linarith [abs_nonneg (x - m)]
            · by_contra h4
              have h5 := abs_lt.1 (not_le.1 h4)
              exact hx ⟨by linarith [h5.1], by linarith [h5.2]⟩
          have h4 : a ^ 2 * f x - (x - m) ^ 2 * f x ≤ 0 := by
            rw [← sub_mul]
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (h0 x)
          exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h4).trans (sq_nonneg _)
    have h3 := integral_mono (((hi.const_mul (a ^ 2)).sub hi2).const_mul (2 * c))
      (hf2.add hq.1) hp
    have h4 : ∫ x, (f x ^ 2 + (Set.Icc (m - a) (m + a)).indicator
        (fun x => c ^ 2 * (a ^ 2 - (x - m) ^ 2) ^ 2) x) = (∫ x, f x ^ 2) + (c ^ 2 * (a ^ 4 *
          (m + a - m) - 2 / 3 * a ^ 2 * (m + a - m) ^ 3 + (m + a - m) ^ 5 / 5) - c ^ 2 * (a ^ 4 *
          (m - a - m) - 2 / 3 * a ^ 2 * (m - a - m) ^ 3 + (m - a - m) ^ 5 / 5)) := by
      rw [← hq.2]
      exact integral_add hf2 hq.1
    have h5 : ∫ x, 2 * c * (a ^ 2 * f x - (x - m) ^ 2 * f x) = 2 * c * (a ^ 2 - v) := by
      rw [integral_const_mul, integral_sub (hi.const_mul _) hi2, integral_const_mul, h1, hv,
        mul_one]
    have h6 : 2 * c * (a ^ 2 - v) ≤ (∫ x, f x ^ 2) + 16 / 15 * c ^ 2 * a ^ 5 := by
      rw [← h5]
      refine h3.trans_eq (h4.trans ?_)
      ring
    have hv2 : v = a ^ 2 / 5 := by linarith
    have h7 : 3 / (5 * a) ≤ ∫ x, f x ^ 2 := by
      have e : 2 * c * (a ^ 2 - v) - 16 / 15 * c ^ 2 * a ^ 5 = 3 / (5 * a) := by
        rw [hv2, hc]
        field_simp
        ring
      linarith
    have h8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h7 2)
      (show 0 ≤ 12 * v by positivity)
    refine le_trans (le_of_eq ?_) h8
    rw [hv2]
    field_simp
    norm_num
  · obtain ⟨s, hs⟩ : ∃ s, s = √(5 : ℝ) := ⟨_, rfl⟩
    have hs0 : 0 < s := by
      rw [hs]
      positivity
    have hs2 : s ^ 2 = 5 := by rw [hs, Real.sq_sqrt (by norm_num)]
    have hs3 : s ^ 3 = 5 * s := by rw [pow_succ, hs2]
    have hs5 : s ^ 5 = 25 * s := by
      rw [show s ^ 5 = (s ^ 2) ^ 2 * s by ring, hs2]
      norm_num
    have hd : permHlDensity = (Set.Icc (-s) s).indicator fun x => 3 / (20 * s) * (5 - x ^ 2) := by
      rw [hs]
      rfl
    have hle : -s ≤ s := by linarith
    have hid : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id
    have i0 := perm_indicator_integral hle (F := fun x => 3 / (20 * s) * (5 * x - x ^ 3 / 3))
      (F' := fun x => 3 / (20 * s) * (5 - x ^ 2)) (fun x => by
        refine ((((hid x).const_mul 5).sub (((hid x).pow 3).div_const 3)).const_mul _).congr_deriv
          ?_
        norm_num) (by fun_prop)
    have i1 := perm_indicator_integral hle
      (F := fun x => 3 / (20 * s) * (5 * (x ^ 2 / 2) - x ^ 4 / 4))
      (F' := fun x => x * (3 / (20 * s) * (5 - x ^ 2))) (fun x => by
        refine (((((hid x).pow 2).div_const 2).const_mul 5).sub
          (((hid x).pow 4).div_const 4)).const_mul _ |>.congr_deriv ?_
        norm_num
        ring) (by fun_prop)
    have i2 := perm_indicator_integral hle
      (F := fun x => 3 / (20 * s) * (5 * (x ^ 3 / 3) - x ^ 5 / 5))
      (F' := fun x => (x - 0) ^ 2 * (3 / (20 * s) * (5 - x ^ 2))) (fun x => by
        refine (((((hid x).pow 3).div_const 3).const_mul 5).sub
          (((hid x).pow 5).div_const 5)).const_mul _ |>.congr_deriv ?_
        norm_num
        ring) (by fun_prop)
    have i3 := perm_indicator_integral hle
      (F := fun x => (3 / (20 * s)) ^ 2 * (25 * x - 10 * (x ^ 3 / 3) + x ^ 5 / 5))
      (F' := fun x => (3 / (20 * s) * (5 - x ^ 2)) ^ 2) (fun x => by
        refine (((((hid x).const_mul 25).sub (((((hid x).pow 3).div_const 3)).const_mul 10)).add
          (((hid x).pow 5).div_const 5)).const_mul _).congr_deriv ?_
        norm_num
        ring) (by fun_prop)
    have e1 : ∀ x, x * permHlDensity x =
        (Set.Icc (-s) s).indicator (fun x => x * (3 / (20 * s) * (5 - x ^ 2))) x := fun x => by
      rw [hd]
      by_cases hx : x ∈ Set.Icc (-s) s <;> simp [hx]
    have e2 : ∀ x, (x - 0) ^ 2 * permHlDensity x =
        (Set.Icc (-s) s).indicator (fun x => (x - 0) ^ 2 * (3 / (20 * s) * (5 - x ^ 2))) x :=
      fun x => by
        rw [hd]
        by_cases hx : x ∈ Set.Icc (-s) s <;> simp [hx]
    have e3 : ∀ x, permHlDensity x ^ 2 =
        (Set.Icc (-s) s).indicator (fun x => (3 / (20 * s) * (5 - x ^ 2)) ^ 2) x := fun x => by
      rw [hd]
      by_cases hx : x ∈ Set.Icc (-s) s <;> simp [hx]
    refine ⟨fun x => ?_, hd ▸ i0.1, ?_, ?_, ?_, ?_⟩
    · rw [hd]
      refine Set.indicator_nonneg (fun y hy => ?_) x
      have h1 : y ^ 2 ≤ s ^ 2 := sq_le_sq' hy.1 hy.2
      exact mul_nonneg (by positivity) (by linarith)
    · rw [hd, i0.2, Odd.neg_pow (by decide), hs3]
      field_simp
      norm_num
    · simp only [e1]
      rw [i1.2, Even.neg_pow (by decide), Even.neg_pow (by decide), sub_self]
    · simp only [e2]
      rw [i2.2, Odd.neg_pow (by decide), Odd.neg_pow (by decide), hs3, hs5]
      field_simp
      norm_num
    · simp only [e3]
      rw [i3.2, Odd.neg_pow (by decide), Odd.neg_pow (by decide), hs3, hs5]
      have e : (3 / (20 * s)) ^ 2 * (25 * s - 10 * (5 * s / 3) + 25 * s / 5) - (3 / (20 * s)) ^ 2 *
          (25 * -s - 10 * (-(5 * s) / 3) + -(25 * s) / 5) = 3 / (5 * s) := by
        field_simp
        norm_num
      rw [e, div_pow, mul_pow, hs2]
      norm_num

end HodgesLehmann

end

end

end Math3.P2
