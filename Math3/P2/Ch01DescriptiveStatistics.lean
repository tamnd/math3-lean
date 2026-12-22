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

Not stated here: a median minimizes absolute deviations, the law of an order statistic, the
mean and variance of the empirical distribution function, the theorem of Glivenko and
Cantelli, and the inequality of Dvoretzky, Kiefer and Wolfowitz.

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

In Lean: the first sentence. The second sentence is not stated. -/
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

In Lean: the first sentence, for `n ≥ 1`. The second sentence is not stated. -/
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

end

end Math3.P2
