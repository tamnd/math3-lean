/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Probability.CDF
import Math3.Core

/-!
# P2 Chapter 1: data and descriptive statistics

This module states and proves results of Chapter 1 of the volume P2.

* I.i.d. samples, the mean and the identity for squared deviations.
* Order statistics, trimmed means, the median, the sample variance and the median absolute
  deviation.
* Sample quantiles and the empirical distribution function, with the sample quantile as a
  quantile of the empirical law.
* The convergence of the empirical distribution function at each point, from the strong law of
  large numbers of Mathlib.
* Kernel density estimates.
* A median minimizes the sum of the absolute deviations.
* The law of an order statistic, and the mean and variance of the empirical distribution function.
* The theorem of Glivenko and Cantelli.

Not stated here: the inequality of Dvoretzky, Kiefer and Wolfowitz.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P2

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

/-! ### Samples -/

/-- Let `F` be a distribution function and `n ≥ 1`. An **i.i.d. sample** of size `n` from `F`
is a list `X_1, ..., X_n` of independent random variables on one probability space, each with
the distribution function `F`. The data `x_1, ..., x_n` are the values `X_1(ω), ..., X_n(ω)`
for one outcome `ω`.

In Lean: the law `μ` of each `X_i` takes the place of `F`, which is `ProbabilityTheory.cdf μ`.
The indices run over `Fin n`. -/
@[book "def:desc-iid-sample"]
def DescIidSample {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) (X : Fin n → Ω → ℝ)
    (μ : Measure ℝ) : Prop :=
  (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧ ∀ i, P.map (X i) = μ

/-! ### The mean and the variance -/

section Data

variable {n : ℕ}

/-- The mean `x̄` of the data `x_1, ..., x_n`. -/
def descMean (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

theorem descMean_mul (x : Fin n → ℝ) : (n : ℝ) * descMean x = ∑ i, x i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · unfold descMean
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp

theorem desc_sum_sub_mean (x : Fin n → ℝ) : ∑ i, (x i - descMean x) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, descMean_mul, sub_self]

theorem desc_sq_identity (x : Fin n → ℝ) (c : ℝ) :
    ∑ i, (x i - c) ^ 2 = ∑ i, (x i - descMean x) ^ 2 + n * (descMean x - c) ^ 2 := by
  set m := descMean x with hm
  have h : ∀ i, (x i - c) ^ 2 = (x i - m) ^ 2 + 2 * (m - c) * (x i - m) + (m - c) ^ 2 :=
    fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hm, desc_sum_sub_mean, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- For all real numbers `x_1, ..., x_n` and `c`,
`∑ (x_i - c)² = ∑ (x_i - x̄)² + n (x̄ - c)²`. So the sum of squared deviations from `c` is
smallest at `c = x̄`, and only there. -/
@[book "prop:desc-mean-minimizes"]
theorem desc_mean_minimizes (x : Fin n → ℝ) (c : ℝ) :
    ∑ i, (x i - c) ^ 2 = ∑ i, (x i - descMean x) ^ 2 + n * (descMean x - c) ^ 2 ∧
      ∑ i, (x i - descMean x) ^ 2 ≤ ∑ i, (x i - c) ^ 2 ∧
      (0 < n → ∑ i, (x i - c) ^ 2 = ∑ i, (x i - descMean x) ^ 2 → c = descMean x) := by
  have h := desc_sq_identity x c
  refine ⟨h, ?_, fun hn heq => ?_⟩
  · have : 0 ≤ (n : ℝ) * (descMean x - c) ^ 2 := by positivity
    linarith
  · have h0 : (n : ℝ) * (descMean x - c) ^ 2 = 0 := by linarith
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have h1 : (descMean x - c) ^ 2 = 0 := (mul_eq_zero.1 h0).resolve_left hn'
    have h2 : descMean x - c = 0 := pow_eq_zero_iff two_ne_zero |>.1 h1
    linarith

/-- Let `X_1, ..., X_n` be a sample with `n ≥ 2`. The **sample variance** is
`S_n² = (1/(n - 1)) ∑ (X_i - X̄_n)²`, and its square root `S_n` is the sample standard deviation.
The same sum divided by `n` is written `σ̂_n²`, so `σ̂_n² = ((n - 1)/n) S_n²`.

In Lean: for data `x`. -/
@[book "def:desc-sample-variance"]
def descSampleVar (x : Fin n → ℝ) : ℝ := (∑ i, (x i - descMean x) ^ 2) / (n - 1)

/-- The sample standard deviation `S_n`. -/
@[book "def:desc-sample-variance"]
def descSampleSd (x : Fin n → ℝ) : ℝ := √(descSampleVar x)

/-- The sum of squared deviations divided by `n`, `σ̂_n²`. -/
@[book "def:desc-sample-variance"]
def descHatVar (x : Fin n → ℝ) : ℝ := (∑ i, (x i - descMean x) ^ 2) / n

theorem descHatVar_eq (x : Fin n → ℝ) (hn : 2 ≤ n) :
    descHatVar x = (n - 1) / n * descSampleVar x := by
  unfold descHatVar descSampleVar
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (n : ℝ) ≠ 0 := by linarith
  field_simp

/-- For all real numbers `x_1, ..., x_n`, `∑ (x_i - x̄)² = ∑ x_i² - n x̄²`. If
`X_1, ..., X_n` is an i.i.d. sample from a law with the variance `σ² < ∞`, then
`E[S_n²] = σ²` and `E[σ̂_n²] = ((n - 1)/n) σ²`.

In Lean: the first sentence.

Partial: The means `E[S_n²] = σ²` and `E[σ̂_n²] = (n - 1)/n σ²` for an i.i.d. sample are left
out. -/
@[book "prop:desc-variance-identity"]
theorem desc_variance_identity (x : Fin n → ℝ) :
    ∑ i, (x i - descMean x) ^ 2 = ∑ i, x i ^ 2 - n * descMean x ^ 2 := by
  have h := desc_sq_identity x 0
  simp only [sub_zero] at h
  linarith

/-! ### Order statistics, medians and quantiles -/

/-- The data in increasing order: `descSort x k` is `x_(k+1)`. -/
def descSort (x : Fin n → ℝ) : Fin n → ℝ := x ∘ Tuple.sort x

theorem descSort_monotone (x : Fin n → ℝ) : Monotone (descSort x) := Tuple.monotone_sort x

/-- Let `X_1, ..., X_n` be a sample. For each outcome `ω`, sort the numbers
`X_1(ω), ..., X_n(ω)` in increasing order, with repeated values kept, and let `X_(k)(ω)` be the
`k`-th of them. The random variables `X_(1) ≤ X_(2) ≤ ... ≤ X_(n)` are the **order statistics**
of the sample.

In Lean: the index `k : Fin n` counts from `0`, so `descOrderStat X k` is `X_(k+1)`. -/
@[book "def:desc-order-statistics"]
def descOrderStat {Ω : Type*} (X : Fin n → Ω → ℝ) (k : Fin n) (ω : Ω) : ℝ :=
  descSort (fun i => X i ω) k

/-- Let `0 ≤ α < 1/2` and `g = ⌊α n⌋`. The **trimmed mean** of the data at the level `α` is
`x̄_α = (1/(n - 2g)) ∑_{i=g+1}^{n-g} x_(i)`, the mean of the values that remain after the `g`
least and the `g` greatest values are removed. -/
@[book "def:desc-trimmed-mean"]
def descTrimmedMean (x : Fin n → ℝ) (α : ℝ) : ℝ :=
  (∑ i ∈ univ.filter (fun i : Fin n => ⌊α * n⌋₊ ≤ i.val ∧ i.val < n - ⌊α * n⌋₊),
      descSort x i) / ((n : ℝ) - 2 * ⌊α * n⌋₊)

/-- The `k`-th of the sorted data, counted from `0`, and `0` past the end. -/
def descSorted (x : Fin n → ℝ) (k : ℕ) : ℝ := (List.ofFn (descSort x)).getD k 0

theorem descSorted_eq (x : Fin n → ℝ) (k : Fin n) : descSorted x k = descSort x k := by
  unfold descSorted
  rw [List.getD_eq_getElem (hn := by simp), List.getElem_ofFn]

/-- The median: the middle value of the sorted data, or the mean of the two middle values when
`n` is even. -/
def descMedian (x : Fin n → ℝ) : ℝ :=
  if n % 2 = 1 then descSorted x (n / 2)
  else (descSorted x (n / 2 - 1) + descSorted x (n / 2)) / 2

/-- Let `m` be the median of the data `x_1, ..., x_n`. The **median absolute deviation** is the
median of the distances `|x_1 - m|, ..., |x_n - m|`. We write it `MAD`. -/
@[book "def:desc-mad"]
def descMad (x : Fin n → ℝ) : ℝ := descMedian fun i => |x i - descMedian x|

/-- Let `0 < p ≤ 1`. The **sample quantile** of order `p` is `X_(k)` with `k = ⌈np⌉`: the
smallest sample value with at least the share `p` of the sample at or below it. -/
@[book "def:desc-sample-quantile"]
def descQuantile (x : Fin n → ℝ) (p : ℝ) : ℝ := descSorted x (⌈n * p⌉₊ - 1)

/-- Let `X_1, ..., X_n` be a sample. Its **empirical distribution function** is
`F_n(x) = (1/n) ∑ 1{X_i ≤ x}`.

In Lean: for data `x`; the function of a random sample is `descEcdf (fun i => X i ω)`. -/
@[book "def:desc-ecdf"]
def descEcdf (x : Fin n → ℝ) (t : ℝ) : ℝ := (#(univ.filter fun i => x i ≤ t) : ℝ) / n

theorem desc_count_sort (x : Fin n → ℝ) (t : ℝ) :
    #(univ.filter fun i => descSort x i ≤ t) = #(univ.filter fun i => x i ≤ t) := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp (Tuple.sort x) (fun i => if x i ≤ t then 1 else 0)

/-- For sorted data, at least `k` values are at most `t` exactly when the `k`-th is. -/
theorem desc_count_le_iff {s : Fin n → ℝ} (hs : Monotone s) (k : Fin n) (t : ℝ) :
    k.val + 1 ≤ #(univ.filter fun i => s i ≤ t) ↔ s k ≤ t := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hsub : univ.filter (fun i => s i ≤ t) ⊆ Finset.Iio k := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Iio]
      by_contra hki
      push Not at hki
      have := hs hki
      linarith [hi.2]
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have hsub : Finset.Iic k ⊆ univ.filter (fun i => s i ≤ t) := by
      intro i hi
      rw [Finset.mem_Iic] at hi
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i, (hs hi).trans h⟩
    have := Finset.card_le_card hsub
    rwa [Fin.card_Iic] at this

/-- For `0 < p ≤ 1` and `k = ⌈np⌉`, `inf {x : F_n(x) ≥ p} = X_(k)`.

In Lean: for data `x` of size `n ≥ 1`. -/
@[book "prop:desc-ecdf-quantile"]
theorem desc_ecdf_quantile (x : Fin n → ℝ) (hn : 0 < n) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    sInf {t | p ≤ descEcdf x t} = descQuantile x p := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set k := ⌈(n : ℝ) * p⌉₊ with hk
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hkn : k ≤ n := Nat.ceil_le.2 (by nlinarith)
  set j : Fin n := ⟨k - 1, by omega⟩
  have hset : {t | p ≤ descEcdf x t} = Set.Ici (descSort x j) := by
    ext t
    rw [Set.mem_ofPred_eq, Set.mem_Ici, ← desc_count_le_iff (descSort_monotone x) j t,
      desc_count_sort, descEcdf, le_div_iff₀ hnr, mul_comm, ← Nat.ceil_le]
    change k ≤ _ ↔ k - 1 + 1 ≤ _
    rw [Nat.sub_add_cancel hk1]
  rw [hset, csInf_Ici, descQuantile, ← hk]
  exact (descSorted_eq x j).symm

end Data

/-! ### Convergence of the empirical distribution function -/

theorem desc_count_freq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) {A : Set ℝ} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (#(univ.filter fun i : Fin n => X i ω ∈ A) : ℝ) / n)
      atTop (𝓝 (P.real (X 0 ⁻¹' A))) := by
  set φ : ℝ → ℝ := A.indicator 1 with hφdef
  have hφ : Measurable φ := measurable_one.indicator hA
  set Y : ℕ → Ω → ℝ := fun i => φ ∘ X i with hYdef
  have hY0 : Y 0 = (X 0 ⁻¹' A).indicator 1 := by
    funext ω
    by_cases h : X 0 ω ∈ A
    · simp [hYdef, hφdef, h]
    · simp [hYdef, hφdef, h]
  have hint : Integrable (Y 0) P := by
    rw [hY0]
    exact (integrable_const (1 : ℝ)).indicator ((hX 0) hA)
  have hindep : Pairwise fun i j => IndepFun (Y i) (Y j) P := by
    intro i j hij
    exact (hind.indepFun hij).comp hφ hφ
  have hident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i => (hid i).comp hφ
  have hmean : P[Y 0] = P.real (X 0 ⁻¹' A) := by
    rw [hY0]
    exact integral_indicator_one ((hX 0) hA)
  filter_upwards [strong_law_ae Y hint hindep hident] with ω hω
  rw [hmean] at hω
  refine hω.congr fun n => ?_
  rw [smul_eq_mul, inv_mul_eq_div, Finset.card_filter, Nat.cast_sum, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : X i ω ∈ A
  · simp [hYdef, hφdef, h]
  · simp [hYdef, hφdef, h]

/-- Let `X_1, X_2, ...` be i.i.d. with the distribution function `F`, and fix `x`. Then
`F_n(x) → F(x)` almost surely, and `F_n(x⁻) → F(x⁻)` almost surely, where `G(x⁻)` is the limit
of `G` from the left at `x`.

In Lean: `F(x) = P(X_0 ≤ x)` and `F(x⁻) = P(X_0 < x)`, and `F_n(x⁻)` is the share of the
`X_i` with `X_i < x`. The variables need only be independent and identically distributed. -/
@[book "thm:desc-ecdf-pointwise"]
theorem desc_ecdf_pointwise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (x : ℝ) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => descEcdf (fun i : Fin n => X i ω) x) atTop
      (𝓝 (P.real (X 0 ⁻¹' Set.Iic x)))) ∧
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (#(univ.filter fun i : Fin n => X i ω < x) : ℝ) / n) atTop
      (𝓝 (P.real (X 0 ⁻¹' Set.Iio x))) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [desc_count_freq X hX hind hid (measurableSet_Iic (a := x))] with ω h
    simpa only [descEcdf, Set.mem_Iic] using h
  · filter_upwards [desc_count_freq X hX hind hid (measurableSet_Iio (a := x))] with ω h
    simpa only [Set.mem_Iio] using h

/-! ### Kernel density estimates -/

section Kernel

variable {n : ℕ}

/-- Let `K` be a probability density on `ℝ` and `h > 0`. The **kernel density estimate** from
the sample `X_1, ..., X_n` with the kernel `K` and the **bandwidth** `h` is
`f̂_h(x) = (1/(nh)) ∑ K((x - X_i)/h)`.

In Lean: for data `x`, at the point `t`. -/
@[book "def:desc-kde"]
def descKde (K : ℝ → ℝ) (h : ℝ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  (n * h)⁻¹ * ∑ i, K ((t - x i) / h)

/-- The function `f̂_h` is a probability density for every sample. If the `X_i` have the
density `f`, then for every `x`, `E[f̂_h(x)] = ∫ K(u) f(x - hu) du`.

In Lean: the first sentence, for `n ≥ 1`.

Partial: The formula for the mean `E[f̂_h(x)]` is left out. -/
@[book "prop:desc-kde-density"]
theorem desc_kde_density {K : ℝ → ℝ} (hK0 : ∀ u, 0 ≤ K u) (hKi : Integrable K)
    (hK1 : ∫ u, K u = 1) {h : ℝ} (hh : 0 < h) (x : Fin n → ℝ) (hn : 0 < n) :
    (∀ t, 0 ≤ descKde K h x t) ∧ ∫ t, descKde K h x t = 1 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun t => ?_, ?_⟩
  · unfold descKde
    have : 0 ≤ ∑ i, K ((t - x i) / h) := Finset.sum_nonneg fun i _ => hK0 _
    positivity
  · have hint : ∀ a : ℝ, Integrable (fun t => K ((t - a) / h)) := by
      intro a
      have h1 : Integrable (fun t => K (t / h)) := hKi.comp_div hh.ne'
      exact h1.comp_sub_right a
    have hone : ∀ a : ℝ, ∫ t, K ((t - a) / h) = h := by
      intro a
      have e := integral_sub_right_eq_self (μ := volume) (fun t => K (t / h)) a
      rw [e, Measure.integral_comp_div, hK1,
        smul_eq_mul, mul_one, abs_of_pos hh]
    unfold descKde
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint (x i)]
    simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel₀ (by positivity)

end Kernel

/-! ### The median minimizes the absolute deviations -/

section MedianMin

variable {n : ℕ}

theorem desc_abs_pairs (x : Fin n → ℝ) (c : ℝ) :
    ∑ i, |x i - c| + ∑ i, |x i - c| =
      ∑ i, (|descSort x i - c| + |descSort x (Fin.rev i) - c|) := by
  have h1 : ∑ i, |descSort x i - c| = ∑ i, |x i - c| :=
    Equiv.sum_comp (Tuple.sort x) fun i => |x i - c|
  have h2 : ∑ i, |descSort x (Fin.rev i) - c| = ∑ i, |descSort x i - c| :=
    Equiv.sum_comp Fin.revPerm fun i => |descSort x i - c|
  rw [Finset.sum_add_distrib, h2, h1]

theorem desc_pair_le {a b c : ℝ} (h : a ≤ c ∧ c ≤ b ∨ b ≤ c ∧ c ≤ a) (c' : ℝ) :
    |a - c| + |b - c| ≤ |a - c'| + |b - c'| := by
  have h1 : |a - b| ≤ |a - c'| + |b - c'| := by
    rw [abs_sub_comm b c']
    exact abs_sub_le a c' b
  rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [abs_of_nonpos (by linarith : a - c ≤ 0), abs_of_nonneg (by linarith : 0 ≤ b - c)]
    rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at h1
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ a - c), abs_of_nonpos (by linarith : b - c ≤ 0)]
    rw [abs_of_nonneg (by linarith : 0 ≤ a - b)] at h1
    linarith

/-- Let `g(c) = ∑ |x_i - c|`. If `n` is odd, `g` has its least value at the median
`x_((n+1)/2)` only. If `n` is even, `g` has its least value at each point of the interval
`[x_(n/2), x_(n/2+1)]`, and so at the median.

In Lean: odd `n = 2m + 1`. The index of `descSort x` counts from `0`. -/
@[book "prop:desc-median-minimizes"]
theorem desc_median_minimizes_odd {m : ℕ} (x : Fin (2 * m + 1) → ℝ) :
    descMedian x = descSort x ⟨m, by omega⟩ ∧
      ∀ c, c ≠ descMedian x → ∑ i, |x i - descMedian x| < ∑ i, |x i - c| := by
  have hmed : descMedian x = descSort x ⟨m, by omega⟩ := by
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    rw [descMedian, ite_eq_left h1, h2]
    exact descSorted_eq x ⟨m, by omega⟩
  refine ⟨hmed, fun c hc => ?_⟩
  rw [hmed] at hc ⊢
  set k : Fin (2 * m + 1) := ⟨m, by omega⟩ with hk
  have hs := descSort_monotone x
  have hrev : Fin.rev k = k := by
    ext
    simp only [hk, Fin.val_rev]
    omega
  have hle : ∀ i, |descSort x i - descSort x k| + |descSort x (Fin.rev i) - descSort x k| ≤
      |descSort x i - c| + |descSort x (Fin.rev i) - c| := by
    intro i
    refine desc_pair_le ?_ c
    rcases le_total i k with h | h
    · refine Or.inl ⟨hs h, hs ?_⟩
      rw [Fin.le_def, Fin.val_rev]
      have h' : i.val ≤ m := h
      change m ≤ _
      omega
    · refine Or.inr ⟨hs ?_, hs h⟩
      rw [Fin.le_def, Fin.val_rev]
      have h' : m ≤ i.val := h
      change _ ≤ m
      omega
  have hlt : ∑ i, (|descSort x i - descSort x k| + |descSort x (Fin.rev i) - descSort x k|) <
      ∑ i, (|descSort x i - c| + |descSort x (Fin.rev i) - c|) := by
    refine Finset.sum_lt_sum (fun i _ => hle i) ⟨k, Finset.mem_univ k, ?_⟩
    rw [hrev, sub_self, abs_zero, add_zero]
    have := abs_pos.2 (sub_ne_zero.2 (Ne.symm hc))
    linarith
  rw [← desc_abs_pairs, ← desc_abs_pairs] at hlt
  linarith

/-- Let `g(c) = ∑ |x_i - c|`. If `n` is odd, `g` has its least value at the median
`x_((n+1)/2)` only. If `n` is even, `g` has its least value at each point of the interval
`[x_(n/2), x_(n/2+1)]`, and so at the median.

In Lean: even `n = 2(m + 1)`. The index of `descSort x` counts from `0`. -/
@[book "prop:desc-median-minimizes"]
theorem desc_median_minimizes_even {m : ℕ} (x : Fin (2 * (m + 1)) → ℝ) :
    descMedian x ∈ Set.Icc (descSort x ⟨m, by omega⟩) (descSort x ⟨m + 1, by omega⟩) ∧
      ∀ c ∈ Set.Icc (descSort x ⟨m, by omega⟩) (descSort x ⟨m + 1, by omega⟩),
        ∀ c', ∑ i, |x i - c| ≤ ∑ i, |x i - c'| := by
  have hs := descSort_monotone x
  refine ⟨?_, fun c hc c' => ?_⟩
  · have h1 : ¬2 * (m + 1) % 2 = 1 := by omega
    have h2 : 2 * (m + 1) / 2 = m + 1 := by omega
    have h3 : descSort x ⟨m, by omega⟩ ≤ descSort x ⟨m + 1, by omega⟩ :=
      hs (Fin.mk_le_mk.2 (Nat.le_succ m))
    have h4 : descSorted x m = descSort x ⟨m, by omega⟩ := descSorted_eq x ⟨m, by omega⟩
    have h5 : descSorted x (m + 1) = descSort x ⟨m + 1, by omega⟩ :=
      descSorted_eq x ⟨m + 1, by omega⟩
    rw [descMedian, ite_eq_right h1, h2, Nat.add_sub_cancel, h4, h5]
    constructor <;> linarith
  · have hle : ∀ i, |descSort x i - c| + |descSort x (Fin.rev i) - c| ≤
        |descSort x i - c'| + |descSort x (Fin.rev i) - c'| := by
      intro i
      refine desc_pair_le ?_ c'
      rcases Nat.lt_or_ge m i.val with h | h
      · refine Or.inr ⟨le_trans (hs ?_) hc.1, le_trans hc.2 (hs ?_)⟩
        · rw [Fin.le_def, Fin.val_rev]
          change _ ≤ m
          omega
        · rw [Fin.le_def]
          exact h
      · refine Or.inl ⟨le_trans (hs ?_) hc.1, le_trans hc.2 (hs ?_)⟩
        · rw [Fin.le_def]
          exact h
        · rw [Fin.le_def, Fin.val_rev]
          change m + 1 ≤ _
          omega
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hle i
    rw [← desc_abs_pairs, ← desc_abs_pairs] at this
    linarith

end MedianMin

/-! ### Counts of a sample -/

section Counts

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → E}

theorem desc_count_measurable (hX : ∀ i, Measurable (X i)) {A : Set E} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) : Measurable fun ω => #(univ.filter fun i => X i ω ∈ A) := by
  simp only [Finset.card_filter]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (hX i hA) measurable_const measurable_const

/-- The number of the values of a sample that fall in `A` has a binomial law. -/
theorem desc_count_law (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) {A : Set E}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) {p : ℝ} (hp : ∀ i, P.real (X i ⁻¹' A) = p)
    (j : ℕ) : P.real {ω | #(univ.filter fun i => X i ω ∈ A) = j} =
      n.choose j * p ^ j * (1 - p) ^ (n - j) := by
  have hset : {ω | #(univ.filter fun i => X i ω ∈ A) = j} =
      ⋃ S ∈ powersetCard j (univ : Finset (Fin n)),
        {ω | (univ.filter fun i => X i ω ∈ A) = S} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_powersetCard, subset_univ, true_and,
      exists_prop, exists_eq_right']
  have hsets : ∀ (S : Finset (Fin n)) (i : Fin n), MeasurableSet (if i ∈ S then A else Aᶜ) := by
    intro S i
    split_ifs
    exacts [hA, hA.compl]
  have hone : ∀ S : Finset (Fin n), {ω | (univ.filter fun i => X i ω ∈ A) = S} =
      ⋂ i ∈ (univ : Finset (Fin n)), X i ⁻¹' (if i ∈ S then A else Aᶜ) := by
    intro S
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_filter, mem_univ, true_and, Set.mem_iInter,
      Set.mem_preimage, forall_const]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ S <;> simp [h]
  have hmS : ∀ S : Finset (Fin n), MeasurableSet {ω | (univ.filter fun i => X i ω ∈ A) = S} := by
    intro S
    rw [hone S]
    exact Finset.measurableSet_biInter _ fun i _ => hX i (hsets S i)
  have hP : ∀ S : Finset (Fin n), P.real {ω | (univ.filter fun i => X i ω ∈ A) = S} =
      p ^ #S * (1 - p) ^ (n - #S) := by
    intro S
    have h1 : ∀ i, (P (X i ⁻¹' (if i ∈ S then A else Aᶜ))).toReal =
        if i ∈ S then p else 1 - p := by
      intro i
      by_cases h : i ∈ S
      · rw [ite_eq_left h, ite_eq_left h]
        exact hp i
      · rw [ite_eq_right h, ite_eq_right h, Set.preimage_compl, ← measureReal_def,
          probReal_compl_eq_one_sub (hX i hA), hp i]
    have e1 : univ.filter (fun i => i ∈ S) = S := by
      ext i
      simp
    have e2 : #(univ.filter fun i => i ∉ S) = n - #S := by
      rw [Finset.filter_not, e1, ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin]
    rw [hone S, measureReal_def,
      hind.measure_inter_preimage_eq_mul univ (sets := fun i => if i ∈ S then A else Aᶜ)
        (fun i _ => hsets S i),
      ENNReal.toReal_prod, prod_congr rfl fun i _ => h1 i, prod_ite, prod_const, prod_const, e1, e2]
  rw [hset, measureReal_biUnion_finset ?_ fun S _ => hmS S,
    sum_congr rfl fun S hS => by rw [hP S, (mem_powersetCard.1 hS).2], sum_const,
    card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  intro S _ S' _ hne
  refine Set.disjoint_left.2 fun ω h h' => hne ?_
  have h1 : (univ.filter fun i => X i ω ∈ A) = S := h
  have h2 : (univ.filter fun i => X i ω ∈ A) = S' := h'
  rw [← h1, h2]

theorem desc_count_law_sum (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) {A : Set E}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) {p : ℝ} (hp : ∀ i, P.real (X i ⁻¹' A) = p)
    (J : Finset ℕ) : P.real {ω | #(univ.filter fun i => X i ω ∈ A) ∈ J} =
      ∑ j ∈ J, n.choose j * p ^ j * (1 - p) ^ (n - j) := by
  have hset : {ω | #(univ.filter fun i => X i ω ∈ A) ∈ J} =
      ⋃ j ∈ J, {ω | #(univ.filter fun i => X i ω ∈ A) = j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, exists_eq_right']
  rw [hset, measureReal_biUnion_finset ?_ fun j _ => ?_]
  · exact sum_congr rfl fun j _ => desc_count_law hX hind hA hp j
  · intro j _ j' _ hne
    refine Set.disjoint_left.2 fun ω h h' => hne ?_
    have h1 : #(univ.filter fun i => X i ω ∈ A) = j := h
    have h2 : #(univ.filter fun i => X i ω ∈ A) = j' := h'
    rw [← h1, h2]
  · exact desc_count_measurable hX hA (measurableSet_singleton j)

/-- The mean and the variance of the share of the values of a sample that fall in `A`. -/
theorem desc_freq_moments (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) {A : Set E}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) {p : ℝ} (hp : ∀ i, P.real (X i ⁻¹' A) = p)
    (hn : 0 < n) :
    P[fun ω => (#(univ.filter fun i => X i ω ∈ A) : ℝ) / n] = p ∧
      variance (fun ω => (#(univ.filter fun i => X i ω ∈ A) : ℝ) / n) P = p * (1 - p) / n := by
  have hnr : (n : ℝ) ≠ 0 := by positivity
  set Y : Fin n → Ω → ℝ := fun i => (X i ⁻¹' A).indicator 1 with hY
  have hYm : ∀ i, Measurable (Y i) := fun i => measurable_one.indicator (hX i hA)
  have hYL : ∀ i, MemLp (Y i) 2 P := by
    intro i
    refine MemLp.of_bound (hYm i).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ X i ⁻¹' A <;> simp [hY, h]
  have hYE : ∀ i, ∫ ω, Y i ω ∂P = p := by
    intro i
    rw [← hp i]
    exact integral_indicator_one (hX i hA)
  have hYV : ∀ i, variance (Y i) P = p * (1 - p) := by
    intro i
    have hsq : Y i ^ 2 = Y i := by
      ext ω
      by_cases h : ω ∈ X i ⁻¹' A <;> simp [hY, h]
    rw [variance_eq_sub (hYL i), hsq, hYE i]
    ring
  have hYI : Pairwise fun i j => IndepFun (Y i) (Y j) P := by
    intro i j hij
    exact (hind.indepFun hij).comp (φ := A.indicator (1 : E → ℝ)) (ψ := A.indicator (1 : E → ℝ))
      (measurable_one.indicator hA) (measurable_one.indicator hA)
  have hfun : (fun ω => (#(univ.filter fun i => X i ω ∈ A) : ℝ) / n) =
      fun ω => (n : ℝ)⁻¹ * (∑ i, Y i) ω := by
    ext ω
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_apply, div_eq_inv_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases h : X i ω ∈ A <;> simp [hY, h]
  rw [hfun]
  constructor
  · rw [integral_const_mul]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hYL i).integrable one_le_two,
      sum_congr rfl fun i _ => hYE i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hnr]
  · rw [variance_const_mul, IndepFun.variance_sum (fun i _ => hYL i) fun i _ j _ hij => hYI hij,
      sum_congr rfl fun i _ => hYV i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- A product `p(1 - p)` is at most `1/4`. -/
theorem desc_quarter (p : ℝ) : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]

end Counts

section OrderLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
  {X : Fin n → Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem desc_order_le_iff (X : Fin n → Ω → ℝ) (k : Fin n) (t : ℝ) (ω : Ω) :
    descOrderStat X k ω ≤ t ↔ k.val + 1 ≤ #(univ.filter fun i => X i ω ∈ Set.Iic t) := by
  rw [descOrderStat, ← desc_count_le_iff (descSort_monotone _) k t, desc_count_sort]
  rfl

/-- Let `X_1, ..., X_n` be an i.i.d. sample from `F`, and `1 ≤ k ≤ n`. For every real `x`,
`P(X_(k) ≤ x) = ∑_{j=k}^n C(n, j) F(x)^j (1 - F(x))^{n-j}`. In particular the maximum has the
distribution function `F(x)^n`, and the minimum has the distribution function
`1 - (1 - F(x))^n`.

In Lean: `k : Fin n` counts from `0`, and `p = F(x)`. -/
@[book "prop:desc-order-statistic-cdf"]
theorem desc_order_statistic_cdf (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) {x p : ℝ}
    (hp : ∀ i, P.real (X i ⁻¹' Set.Iic x) = p) :
    (∀ k : Fin n, P.real {ω | descOrderStat X k ω ≤ x} =
      ∑ j ∈ Icc (k.val + 1) n, n.choose j * p ^ j * (1 - p) ^ (n - j)) ∧
    (∀ hn : 0 < n, P.real {ω | descOrderStat X ⟨n - 1, by omega⟩ ω ≤ x} = p ^ n) ∧
    ∀ hn : 0 < n, P.real {ω | descOrderStat X ⟨0, hn⟩ ω ≤ x} = 1 - (1 - p) ^ n := by
  have hmain : ∀ k : Fin n, P.real {ω | descOrderStat X k ω ≤ x} =
      ∑ j ∈ Icc (k.val + 1) n, n.choose j * p ^ j * (1 - p) ^ (n - j) := by
    intro k
    rw [← desc_count_law_sum hX hind measurableSet_Iic hp]
    congr 1
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, desc_order_le_iff, mem_Icc]
    exact ⟨fun h => ⟨h, (card_filter_le _ _).trans (by simp)⟩, fun h => h.1⟩
  refine ⟨hmain, fun hn => ?_, fun hn => ?_⟩
  · rw [hmain]
    simp only [Nat.sub_add_cancel hn, Icc_self, sum_singleton, Nat.choose_self, Nat.cast_one,
      one_mul, Nat.sub_self, pow_zero, mul_one]
  · rw [hmain]
    have h1 := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow, ← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot (by omega)] at h1
    have h2 : Icc (0 + 1) n = Ico (0 + 1) (n + 1) := by
      ext j
      simp only [mem_Icc, mem_Ico]
      omega
    have h3 : ∑ j ∈ Icc (0 + 1) n, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) =
        ∑ j ∈ Ico (0 + 1) (n + 1), p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ) := by
      rw [h2]
      exact sum_congr rfl fun j _ => by ring
    rw [h3]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h1
    linarith

/-- Let `X_1, ..., X_n` be an i.i.d. sample from `F`, and fix `x`. Then `n F_n(x)` has the
binomial law with the parameters `n` and `F(x)`. So `E[F_n(x)] = F(x)` and
`Var(F_n(x)) = F(x)(1 - F(x))/n ≤ 1/(4n)`.

In Lean: `p = F(x)`, and the first part gives the chance of each value `j` of `n F_n(x)`. -/
@[book "prop:desc-ecdf-moments"]
theorem desc_ecdf_moments (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hn : 0 < n)
    {x p : ℝ} (hp : ∀ i, P.real (X i ⁻¹' Set.Iic x) = p) :
    (∀ j : ℕ, P.real {ω | n * descEcdf (fun i => X i ω) x = j} =
      n.choose j * p ^ j * (1 - p) ^ (n - j)) ∧
    P[fun ω => descEcdf (fun i => X i ω) x] = p ∧
    variance (fun ω => descEcdf (fun i => X i ω) x) P = p * (1 - p) / n ∧
    p * (1 - p) / n ≤ 1 / (4 * n) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have h := desc_freq_moments hX hind (measurableSet_Iic (a := x)) hp hn
  refine ⟨fun j => ?_, h.1, h.2, ?_⟩
  · rw [← desc_count_law hX hind measurableSet_Iic hp j]
    congr 1
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, descEcdf, mul_div_cancel₀ _ hnr.ne', Nat.cast_inj]
    rfl
  · rw [← div_div]
    exact div_le_div_of_nonneg_right (desc_quarter p) hnr.le

end OrderLaw

/-! ### The theorem of Glivenko and Cantelli -/

/-- The quantile of a distribution function: `p ≤ F(x)` exactly when `t ≤ x`. -/
theorem desc_quantile_point (ν : Measure ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ t, ∀ x, p ≤ cdf ν x ↔ t ≤ x := by
  have hne : {x | p ≤ cdf ν x}.Nonempty :=
    ((tendsto_cdf_atTop ν).eventually (Ici_mem_nhds hp1)).exists
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually (Iio_mem_nhds hp0)).exists
  have hbdd : BddBelow {x | p ≤ cdf ν x} := by
    refine ⟨a, fun x hx => ?_⟩
    by_contra hlt
    have h1 : cdf ν x ≤ cdf ν a := monotone_cdf ν (not_le.1 hlt).le
    have h2 : p ≤ cdf ν x := hx
    have h3 : cdf ν a < p := ha
    linarith
  refine ⟨sInf {x | p ≤ cdf ν x}, fun x => ⟨fun hx => csInf_le hbdd hx, fun hx => ?_⟩⟩
  refine le_trans ?_ (monotone_cdf ν hx)
  have hlim : Tendsto (cdf ν) (𝓝[>] sInf {x | p ≤ cdf ν x}) (𝓝 (cdf ν (sInf {x | p ≤ cdf ν x}))) :=
    ((cdf ν).right_continuous _).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨s, hs, hsy⟩ := exists_lt_of_csInf_lt hne hy
  exact le_trans hs (monotone_cdf ν hsy.le)

/-- Let `X_1, X_2, ...` be i.i.d. with the distribution function `F`, and let `F_n` be the
empirical distribution function of `X_1, ..., X_n`. Then `sup_x |F_n(x) - F(x)| → 0` almost
surely.

In Lean: `F` is the distribution function `cdf` of the law of `X_0`. -/
@[book "thm:desc-glivenko-cantelli"]
theorem desc_glivenko_cantelli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => ⨆ x, |descEcdf (fun i : Fin n => X i ω) x - cdf (P.map (X 0)) x|)
      atTop (𝓝 0) := by
  set ν := P.map (X 0) with hν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have hq : ∀ p : ℚ, ∃ t, 0 < p → p < 1 → ∀ x, (p : ℝ) ≤ cdf ν x ↔ t ≤ x := by
    intro p
    by_cases hp : 0 < p ∧ p < 1
    · obtain ⟨t, ht⟩ := desc_quantile_point ν (p := p) (by exact_mod_cast hp.1)
        (by exact_mod_cast hp.2)
      exact ⟨t, fun _ _ => ht⟩
    · exact ⟨0, fun h0 h1 => absurd ⟨h0, h1⟩ hp⟩
  choose t ht using hq
  have hF : ∀ x, P.real (X 0 ⁻¹' Set.Iic x) = cdf ν x := by
    intro x
    rw [cdf_eq_real, hν, map_measureReal_apply (hX 0) measurableSet_Iic]
  have hG : ∀ p : ℚ, 0 < p → p < 1 → P.real (X 0 ⁻¹' Set.Iio (t p)) ≤ p := by
    intro p h0 h1
    rw [← map_measureReal_apply (hX 0) measurableSet_Iio, ← hν]
    have hle : ν (Set.Iio (t p)) ≤ ENNReal.ofReal p := by
      rw [← measure_cdf ν, (cdf ν).measure_Iio (tendsto_cdf_atBot ν), sub_zero]
      refine ENNReal.ofReal_le_ofReal
        (le_of_tendsto ((monotone_cdf ν).tendsto_leftLim (t p)) ?_)
      filter_upwards [self_mem_nhdsWithin] with x hx
      refine le_of_lt ?_
      by_contra hcon
      exact absurd ((ht p h0 h1 x).1 (not_lt.1 hcon)) (not_le.2 hx)
    exact ENNReal.toReal_le_of_le_ofReal (by exact_mod_cast h0.le) hle
  have hae := ae_all_iff.2 fun p : ℚ => (desc_ecdf_pointwise X hX hind hid (t p)).1
  have hae' := ae_all_iff.2 fun p : ℚ => (desc_ecdf_pointwise X hX hind hid (t p)).2
  filter_upwards [hae, hae'] with ω h1 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / ε)
  have hkr : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk0 : 0 < k := by exact_mod_cast hkr
  have hkε : 1 / (k : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hε] at hk
    rw [div_lt_iff₀ hkr]
    linarith
  set q : ℕ → ℚ := fun j => j / k with hqdef
  have hqr : ∀ j, ((q j : ℚ) : ℝ) = j / k := fun j => by simp [hqdef]
  have hqpos : ∀ j, 0 < j → 0 < q j := fun j hj => by
    have : (0 : ℚ) < k := by exact_mod_cast hk0
    have : (0 : ℚ) < j := by exact_mod_cast hj
    positivity
  have hqlt : ∀ j, j < k → q j < 1 := fun j hj => by
    have h0 : (0 : ℚ) < k := by exact_mod_cast hk0
    rw [hqdef]
    exact (div_lt_one h0).2 (by exact_mod_cast hj)
  have hev : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range k,
      |descEcdf (fun i : Fin n => X i ω) (t (q j)) - P.real (X 0 ⁻¹' Set.Iic (t (q j)))| < ε / 4 ∧
      |(#(univ.filter fun i : Fin n => X i ω < t (q j)) : ℝ) / n -
        P.real (X 0 ⁻¹' Set.Iio (t (q j)))| < ε / 4 := by
    refine (Filter.eventually_all_finset _).2 fun j _ => ?_
    refine ((Metric.tendsto_nhds.1 (h1 (q j)) (ε / 4) (by positivity)).and
      (Metric.tendsto_nhds.1 (h2 (q j)) (ε / 4) (by positivity))).mono fun n hn => ?_
    simpa only [Real.dist_eq] using hn
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  refine ⟨n₀, fun n hn => ?_⟩
  have hsup : ⨆ x, |descEcdf (fun i : Fin n => X i ω) x - cdf ν x| ≤ ε / 2 := by
    refine ciSup_le fun x => ?_
    have hF0 := cdf_nonneg ν x
    have hF1 := cdf_le_one ν x
    have hE0 : 0 ≤ descEcdf (fun i : Fin n => X i ω) x :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hE1 : descEcdf (fun i : Fin n => X i ω) x ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      have : #(univ.filter fun i : Fin n => X i ω ≤ x) ≤ n := (card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    set j := ⌊(k : ℝ) * cdf ν x⌋₊ with hj
    have hj1 : (j : ℝ) / k ≤ cdf ν x := by
      rw [div_le_iff₀ hkr, mul_comm]
      exact Nat.floor_le (by positivity)
    have hj2 : cdf ν x < (j + 1 : ℝ) / k := by
      rw [lt_div_iff₀ hkr, mul_comm]
      exact Nat.lt_floor_add_one _
    have hsplit : (j + 1 : ℝ) / k = j / k + 1 / k := add_div _ _ _
    rw [abs_le]
    constructor
    · -- the lower bound
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0, Nat.cast_zero, zero_div] at hsplit
        rw [h0, Nat.cast_zero] at hj2
        rw [hsplit] at hj2
        linarith
      · have hjk : j - 1 < k := by
          have : (j : ℝ) ≤ k := by
            rw [div_le_iff₀ hkr] at hj1
            nlinarith
          have : j ≤ k := by exact_mod_cast this
          omega
        rcases Nat.lt_or_ge j k with hlt | hge
        · have hb := (ht (q j) (hqpos j h0) (hqlt j hlt) x).1 (by rw [hqr]; exact hj1)
          have hc := (ht (q j) (hqpos j h0) (hqlt j hlt) (t (q j))).2 le_rfl
          rw [hqr] at hc
          have hd := (abs_lt.1 (hn₀ n hn j (Finset.mem_range.2 hlt)).1).1
          rw [hF] at hd
          have he : descEcdf (fun i : Fin n => X i ω) (t (q j)) ≤
              descEcdf (fun i : Fin n => X i ω) x := by
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact_mod_cast card_le_card
              (monotone_filter_right _ fun (i : Fin n) _ (hi : X i ω ≤ t (q j)) => hi.trans hb)
          linarith
        · -- here `F(x) = 1`
          have hjk' : j = k := by omega
          rcases Nat.eq_zero_or_pos (j - 1) with h00 | h00
          · have hk1 : (k : ℝ) = 1 := by
              have : k = 1 := by omega
              exact_mod_cast this
            rw [hk1] at hkε
            linarith
          · have hq0 := hqpos (j - 1) h00
            have hq1 := hqlt (j - 1) hjk
            have hj3 : ((j - 1 : ℕ) : ℝ) / k = j / k - 1 / k := by
              rw [Nat.cast_sub h0, Nat.cast_one, sub_div]
            have hpos : 0 < 1 / (k : ℝ) := by positivity
            have hb := (ht (q (j - 1)) hq0 hq1 x).1 (by rw [hqr, hj3]; linarith)
            have hc := (ht (q (j - 1)) hq0 hq1 (t (q (j - 1)))).2 le_rfl
            rw [hqr, hj3] at hc
            have hd := (abs_lt.1 (hn₀ n hn (j - 1) (Finset.mem_range.2 hjk)).1).1
            rw [hF] at hd
            have he : descEcdf (fun i : Fin n => X i ω) (t (q (j - 1))) ≤
                descEcdf (fun i : Fin n => X i ω) x := by
              refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
              exact_mod_cast card_le_card
                (monotone_filter_right _ fun (i : Fin n) _
                  (hi : X i ω ≤ t (q (j - 1))) => hi.trans hb)
            have hjj : (j : ℝ) / k = 1 := by rw [hjk', div_self hkr.ne']
            linarith
    · -- the upper bound
      rcases Nat.lt_or_ge (j + 1) k with hlt | hge
      · have hq0 := hqpos (j + 1) j.succ_pos
        have hq1 := hqlt (j + 1) hlt
        have hb : x < t (q (j + 1)) := by
          by_contra hcon
          have := (ht _ hq0 hq1 x).2 (not_lt.1 hcon)
          rw [hqr] at this
          push_cast at this
          linarith
        have hc := hG _ hq0 hq1
        rw [hqr] at hc
        push_cast at hc
        have hd := (abs_lt.1 (hn₀ n hn (j + 1) (Finset.mem_range.2 hlt)).2).2
        have he : descEcdf (fun i : Fin n => X i ω) x ≤
            (#(univ.filter fun i : Fin n => X i ω < t (q (j + 1))) : ℝ) / n := by
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast card_le_card
            (monotone_filter_right _ fun (i : Fin n) _ (hi : X i ω ≤ x) => lt_of_le_of_lt hi hb)
        linarith
      · have hj4 : 1 ≤ (j + 1 : ℝ) / k := by
          rw [le_div_iff₀ hkr, one_mul]
          exact_mod_cast hge
        linarith
  have hnn : 0 ≤ ⨆ x, |descEcdf (fun i : Fin n => X i ω) x - cdf ν x| :=
    Real.iSup_nonneg fun x => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end

end Math3.P2
