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

Not stated here: the uniform law of the ranks, the null law of the signed-rank statistic, the
moments of the signed-rank and rank-sum statistics, the count of positive Walsh averages, the
interval from the sign test, the bound for the Hodges-Lehmann estimator, the exact level of
permutation tests, the validity of Monte Carlo p-values, the limit law of the Kruskal-Wallis
statistic, the law of the Kolmogorov-Smirnov statistic, the asymptotic relative efficiency and
its value for the sign test.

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
  have h2 : ∑ j, permRank y j * 2 = n * (n + 1) := by
    rw [← sum_mul, mul_two]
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
    simp only [Fin.coe_castAdd, Fin.coe_natAdd] at hv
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

end

end Math3.P2
