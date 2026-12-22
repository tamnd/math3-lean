/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Math3.P2.Ch03PointEstimation
import Math3.P2.Ch02SamplingLaws

/-!
# P2 Chapter 9: the bootstrap

This module states and proves results of Chapter 9 of the volume P2.

* Statistical functionals, the empirical law and plug-in estimates.
* The mean of the plug-in variance.
* Bootstrap samples and the bootstrap distribution, and the number of distinct resamples.
* The bootstrap standard error and bias, percentile intervals and bootstrap-`t` intervals.
* Percentile intervals respect nondecreasing maps.
* The chance that a resample keeps the largest value.
* The parametric bootstrap.
* The jackknife, its removal of the `1/n` bias, and the jackknife of the mean.

Not stated here: the two errors of the Monte Carlo bootstrap, the consistency of the bootstrap
of the mean, the bound for normal laws with close scales, the law of `n(θ - X_(n))` for a
uniform sample, the jackknife of the median, and the level of a Monte Carlo test.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P2

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-! ### Plug-in estimates -/

/-- A **statistical functional** is a map `T : 𝓕 → ℝ`. When the data are an i.i.d. sample from
`F ∈ 𝓕`, the number `θ = T(F)` is the parameter that `T` describes.

In Lean: `T` acts on laws on `ℝ` in place of distribution functions. -/
@[book "def:boot-functional"]
abbrev BootFunctional : Type := Measure ℝ → ℝ

/-- The empirical law of the data `x`, with the mass `1/n` at each `x_i`. -/
def bootEmpirical {n : ℕ} (x : Fin n → ℝ) : Measure ℝ :=
  ((n : ℝ≥0∞)⁻¹) • ∑ i, Measure.dirac (x i)

/-- The **plug-in principle** estimates `θ = T(F)` by `θ̂ = T(F_n)`, the same functional applied
to the empirical distribution function. The number `T(F_n)` is the plug-in estimate of `θ`. -/
@[book "def:boot-plug-in"]
def bootPlugIn {n : ℕ} (T : BootFunctional) (x : Fin n → ℝ) : ℝ := T (bootEmpirical x)

/-- Let `X_1, ..., X_n` be i.i.d. with the variance `σ²`, and let `σ̂_n² = T(F_n)` be the
plug-in variance. Then `E σ̂_n² = (n - 1)/n σ²` and `b(σ²) = -σ²/n`.

In Lean: for pairwise independent `X_i` in `L²` with one mean and the variance `σ²`, and
`n ≥ 2`. The plug-in variance is `descHatVar`. The estimate of the variance of `X̄_n` is not
stated. -/
@[book "prop:boot-plug-in-variance"]
theorem boot_plug_in_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hn : 2 ≤ n) {μ σ2 : ℝ}
    (hL2 : ∀ i, MemLp (X i) 2 P) (hind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hmean : ∀ i, P[X i] = μ) (hvar : ∀ i, variance (X i) P = σ2) :
    P[fun ω => descHatVar fun i => X i ω] = (n - 1) / n * σ2 ∧
      P[fun ω => descHatVar fun i => X i ω] - σ2 = -(σ2 / n) := by
  have h : P[fun ω => descHatVar fun i => X i ω] = (n - 1) / n * σ2 := by
    simp_rw [descHatVar_eq _ hn]
    rw [integral_const_mul, sdist_unbiased_s2 hn hL2 hind hmean hvar]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  refine ⟨h, ?_⟩
  rw [h]
  field_simp
  ring

/-! ### The bootstrap distribution -/

/-- A **bootstrap sample** is a sample `X_1*, ..., X_n*` that is i.i.d. from `F_n`: each
`X_j* = x_{J_j}`, where `J_1, ..., J_n` are independent and uniform on `{1, ..., n}`.

In Lean: the resample of `x` for the indices `J`. -/
@[book "def:boot-bootstrap-law"]
def bootResample {n : ℕ} (x : Fin n → ℝ) (J : Fin n → Fin n) : Fin n → ℝ := x ∘ J

/-- The value `θ̂* = s(X_1*, ..., X_n*)` is a bootstrap replicate of `θ̂`. Its law under `P*` is
the **bootstrap distribution** of `θ̂`.

In Lean: the law of `s` at the resample, for `J` uniform on the `n^n` index maps. -/
@[book "def:boot-bootstrap-law"]
def bootDist {n : ℕ} (s : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Measure ℝ :=
  (((n : ℝ≥0∞) ^ n)⁻¹) • ∑ J : Fin n → Fin n, Measure.dirac (s (bootResample x J))

/-- Count two resamples as the same when they have the same counts `(m_1, ..., m_n)`. Then
there are `C(2n - 1, n)` distinct resamples of `n` points.

In Lean: a resample up to its counts is a multiset of `n` indices, an element of
`Sym (Fin n) n`. -/
@[book "thm:boot-distinct-resamples"]
theorem boot_distinct_resamples (n : ℕ) :
    Fintype.card (Sym (Fin n) n) = (2 * n - 1).choose n := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, two_mul]

/-- The ideal **bootstrap standard error** of `θ̂` is `se_boot = (Var* θ̂*)^{1/2}`, the standard
deviation of the bootstrap distribution. -/
@[book "def:boot-standard-error"]
def bootSe {n : ℕ} (s : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  √(variance id (bootDist s x))

/-- The Monte Carlo estimate of the bootstrap standard error from `B` replicates is
`(1/(B - 1) ∑_b (θ̂_b* - θ̄*)²)^{1/2}`, with `θ̄* = (1/B) ∑_b θ̂_b*`. -/
@[book "def:boot-standard-error"]
def bootSeMC {B : ℕ} (θs : Fin B → ℝ) : ℝ := √(descSampleVar θs)

/-- The bootstrap estimate of the bias of `θ̂` is `E* θ̂* - θ̂`. -/
@[book "def:boot-standard-error"]
def bootBias {n : ℕ} (s : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ t, t ∂bootDist s x - s x

/-- The Monte Carlo estimate `θ̄* - θ̂` of the bootstrap bias. -/
@[book "def:boot-standard-error"]
def bootBiasMC {B : ℕ} (θs : Fin B → ℝ) (θh : ℝ) : ℝ := descMean θs - θh

/-! ### Bootstrap intervals -/

/-- The **bootstrap percentile interval** of level `1 - α` is `[q*_{α/2}, q*_{1 - α/2}]`.

In Lean: `q*_p` is the sample quantile of order `p` of the replicates `θs`. -/
@[book "def:boot-percentile"]
def bootPercentile {B : ℕ} (θs : Fin B → ℝ) (α : ℝ) : Set ℝ :=
  Set.Icc (descQuantile θs (α / 2)) (descQuantile θs (1 - α / 2))

/-- Let `se` be a standard error computed from the data, and `se_b*` the same formula applied
to the resample `b`. Let `t_p*` be the sample quantile of order `p` of the values
`Z_b* = (θ̂_b* - θ̂)/se_b*`. The **bootstrap-t interval** of level `1 - α` is
`[θ̂ - t*_{1-α/2} se, θ̂ - t*_{α/2} se]`. -/
@[book "def:boot-bootstrap-t"]
def bootTInterval {B : ℕ} (θh se : ℝ) (θs ses : Fin B → ℝ) (α : ℝ) : Set ℝ :=
  Set.Icc (θh - descQuantile (fun b => (θs b - θh) / ses b) (1 - α / 2) * se)
    (θh - descQuantile (fun b => (θs b - θh) / ses b) (α / 2) * se)

/-- A sample quantile of order `p ≤ 1` commutes with a nondecreasing map. -/
theorem boot_quantile_comp {B : ℕ} (θs : Fin B → ℝ) {m : ℝ → ℝ} (hm : Monotone m) (hB : 0 < B)
    {p : ℝ} (hp : p ≤ 1) : descQuantile (m ∘ θs) p = m (descQuantile θs p) := by
  have hsort : descSort (m ∘ θs) = m ∘ descSort θs :=
    Tuple.unique_monotone (f := m ∘ θs) (Tuple.monotone_sort _)
      (hm.comp (Tuple.monotone_sort θs))
  have hk : ⌈(B : ℝ) * p⌉₊ - 1 < B := by
    have : ⌈(B : ℝ) * p⌉₊ ≤ B := Nat.ceil_le.2 (mul_le_of_le_one_right (Nat.cast_nonneg B) hp)
    omega
  unfold descQuantile
  rw [descSorted_eq (m ∘ θs) ⟨_, hk⟩, descSorted_eq θs ⟨_, hk⟩, hsort]
  rfl

/-- Let `m` be a strictly increasing function, and estimate `φ = m(θ)` by `m(θ̂)`. If the
percentile interval for `φ` uses the replicates `m(θ̂_1*), ..., m(θ̂_B*)` of the same resamples,
it is `[m(q*_{α/2}), m(q*_{1-α/2})]`.

In Lean: for every nondecreasing `m`, `B ≥ 1` and `0 ≤ α ≤ 2`. -/
@[book "prop:boot-percentile-invariance"]
theorem boot_percentile_invariance {B : ℕ} (θs : Fin B → ℝ) {m : ℝ → ℝ} (hm : Monotone m)
    (hB : 0 < B) {α : ℝ} (hα : 0 ≤ α) (hα2 : α ≤ 2) :
    bootPercentile (m ∘ θs) α =
      Set.Icc (m (descQuantile θs (α / 2))) (m (descQuantile θs (1 - α / 2))) := by
  rw [bootPercentile, boot_quantile_comp θs hm hB (by linarith),
    boot_quantile_comp θs hm hB (by linarith)]

/-- Let `X_1, ..., X_n` be i.i.d. uniform on `(0, θ)`. For every sample with distinct values,
`P*(X*_(n) = X_(n)) = 1 - (1 - 1/n)^n ≥ 1 - e^{-1}`, and this probability tends to
`1 - e^{-1}`.

In Lean: the resample keeps the largest value `x_{i₀}` when some index `J_j` is `i₀`. The
chance of that, over the `n^n` index maps, is `1 - (1 - 1/n)^n ≥ 1 - e^{-1}`. The limit and the
law of `n(θ - X_(n))` are not stated. -/
@[book "thm:boot-max-fails"]
theorem boot_max_fails {n : ℕ} (hn : 1 ≤ n) (i₀ : Fin n) :
    (#(univ.filter fun J : Fin n → Fin n => ∃ j, J j = i₀) : ℝ) / n ^ n = 1 - (1 - 1 / n) ^ n ∧
      1 - Real.exp (-1) ≤ 1 - (1 - 1 / n) ^ n := by
  have hc : #(univ.filter fun J : Fin n → Fin n => ¬∃ j, J j = i₀) = (n - 1) ^ n := by
    rw [show (univ.filter fun J : Fin n → Fin n => ¬∃ j, J j = i₀) =
      Fintype.piFinset fun _ => univ.erase i₀ by ext J; simp [Fintype.mem_piFinset]]
    simp
  have hs := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Fin n)))
    (fun J => ∃ j, J j = i₀)
  rw [hc, card_univ, Fintype.card_fun, Fintype.card_fin] at hs
  have hle : (n - 1) ^ n ≤ n ^ n := Nat.pow_le_pow_left (Nat.sub_le n 1) n
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hA : (#(univ.filter fun J : Fin n → Fin n => ∃ j, J j = i₀) : ℝ) =
      (n : ℝ) ^ n - ((n : ℝ) - 1) ^ n := by
    rw [Nat.eq_sub_of_add_eq hs, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hn,
      Nat.cast_one]
  refine ⟨?_, ?_⟩
  · rw [hA, sub_div, div_self (pow_ne_zero _ hn0), one_sub_div hn0, div_pow]
  · have := Real.one_sub_div_pow_le_exp_neg (n := n) (t := 1) (by exact_mod_cast hn)
    linarith

/-- Let `θ̂` be an estimate of `θ` in the model `{P_θ}`. The **parametric bootstrap** draws
samples `X_1*, ..., X_n*` i.i.d. from `P_θ̂` and computes the statistic on each of them.

In Lean: the law of the sample `X_1*, ..., X_n*`. -/
@[book "def:boot-parametric"]
def bootParametric {Θ : Type*} (P : PestModel Θ ℝ) [∀ θ, IsProbabilityMeasure (P θ)] (θh : Θ)
    (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => P θh

/-! ### The jackknife

The sample has `n + 1` values, so that each leave-one-out sample has `n` values. The statistic
`s k` acts on samples of size `k`. -/

section Jackknife

variable {n : ℕ}

/-- The leave-one-out estimate `θ̂_(i)`: the statistic of the `n` values without `x_i`. -/
@[book "def:boot-jackknife"]
def bootLoo (s : (k : ℕ) → (Fin k → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  s n (x ∘ i.succAbove)

/-- The mean `θ̂_(·)` of the leave-one-out estimates. -/
@[book "def:boot-jackknife"]
def bootJackMean (s : (k : ℕ) → (Fin k → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i, bootLoo s x i) / (n + 1)

/-- The jackknife estimate of the bias, `b_J = (N - 1)(θ̂_(·) - θ̂)` for the sample size
`N = n + 1`. -/
@[book "def:boot-jackknife"]
def bootJackBias (s : (k : ℕ) → (Fin k → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  n * (bootJackMean s x - s (n + 1) x)

/-- The jackknife estimate of the variance, `v_J = (N - 1)/N ∑ (θ̂_(i) - θ̂_(·))²`. -/
@[book "def:boot-jackknife"]
def bootJackVar (s : (k : ℕ) → (Fin k → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  n / (n + 1) * ∑ i, (bootLoo s x i - bootJackMean s x) ^ 2

/-- Let `θ̂ = s(x_1, ..., x_n)`. The leave-one-out estimate `θ̂_(i)` is the statistic of the
`n - 1` values without `x_i`, and `θ̂_(·)` is their mean. The **jackknife** estimates of the
bias and of the variance of `θ̂` are `b_J = (n - 1)(θ̂_(·) - θ̂)` and
`v_J = (n - 1)/n ∑ (θ̂_(i) - θ̂_(·))²`. The bias-corrected estimate is `θ̂_J = θ̂ - b_J`.

In Lean: the sample size is `n + 1`. -/
@[book "def:boot-jackknife"]
def bootJackCorrected (s : (k : ℕ) → (Fin k → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  s (n + 1) x - bootJackBias s x

/-- Suppose that for every sample size `k` the statistic `θ̂` of `k` i.i.d. values has the mean
`E θ̂ = θ + a/k + b/k²`. Then for `n ≥ 2`, `E θ̂_J = θ - b/(n(n - 1))`.

In Lean: the sample size is `n + 1` with `n ≥ 1`, and the hypothesis is used for the sizes
`n + 1` and `n`, for the whole sample `X` and its leave-one-out samples. -/
@[book "thm:boot-jackknife-bias"]
theorem boot_jackknife_bias {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : (k : ℕ) → (Fin k → ℝ) → ℝ) (X : Ω → Fin (n + 1) → ℝ) (hn : 1 ≤ n) {θ a b : ℝ}
    (h0i : Integrable (fun ω => s (n + 1) (X ω)) P)
    (h1i : ∀ i : Fin (n + 1), Integrable (fun ω => s n (X ω ∘ i.succAbove)) P)
    (h0 : ∫ ω, s (n + 1) (X ω) ∂P = θ + a / (n + 1) + b / (n + 1) ^ 2)
    (h1 : ∀ i : Fin (n + 1), ∫ ω, s n (X ω ∘ i.succAbove) ∂P = θ + a / n + b / n ^ 2) :
    ∫ ω, bootJackCorrected s (X ω) ∂P = θ - b / ((n + 1) * n) := by
  have hs : Integrable (fun ω => ∑ i : Fin (n + 1), s n (X ω ∘ i.succAbove)) P :=
    integrable_finsetSum _ fun i _ => h1i i
  have hd : Integrable (fun ω => (∑ i : Fin (n + 1), s n (X ω ∘ i.succAbove)) / (n + 1)) P :=
    hs.div_const _
  have hd0 : Integrable
      (fun ω => (∑ i : Fin (n + 1), s n (X ω ∘ i.succAbove)) / (n + 1) - s (n + 1) (X ω)) P :=
    hd.sub h0i
  have hd1 : Integrable (fun ω => (n : ℝ) *
      ((∑ i : Fin (n + 1), s n (X ω ∘ i.succAbove)) / (n + 1) - s (n + 1) (X ω))) P :=
    hd0.const_mul _
  simp only [bootJackCorrected, bootJackBias, bootJackMean, bootLoo]
  rw [integral_sub h0i hd1, integral_const_mul, integral_sub hd h0i, integral_div,
    integral_finsetSum _ fun i _ => h1i i, h0]
  simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- For `θ̂ = x̄`, the jackknife bias estimate is 0 and `v_J = s²/n`, where `s²` is the sample
variance.

In Lean: the sample size is `n + 1`, so `v_J = s²/(n + 1)`. -/
@[book "prop:boot-jackknife-mean"]
theorem boot_jackknife_mean (x : Fin (n + 1) → ℝ) (hn : 1 ≤ n) :
    bootJackBias (fun _ y => descMean y) x = 0 ∧
      bootJackVar (fun _ y => descMean y) x = descSampleVar x / (n + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hloo : ∀ i, bootLoo (fun _ y => descMean y) x i = ((∑ j, x j) - x i) / n := by
    intro i
    simp only [bootLoo, descMean, Function.comp_apply]
    rw [Fin.sum_univ_succAbove x i]
    ring
  have hmean : bootJackMean (fun _ y => descMean y) x = (∑ j, x j) / (n + 1) := by
    rw [bootJackMean]
    simp only [hloo]
    rw [← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have hdm : descMean x = (∑ j, x j) / (n + 1) := by
    rw [descMean]
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · rw [bootJackBias, hmean]
    change (n : ℝ) * ((∑ j, x j) / (n + 1) - descMean x) = 0
    rw [hdm, sub_self, mul_zero]
  · rw [bootJackVar, hmean]
    simp only [hloo]
    have ht : ∀ i, (((∑ j, x j) - x i) / n - (∑ j, x j) / (n + 1)) ^ 2 =
        (x i - (∑ j, x j) / (n + 1)) ^ 2 / n ^ 2 := by
      intro i
      field_simp
      ring
    rw [sum_congr rfl fun i _ => ht i, ← sum_div, descSampleVar, hdm]
    have hc : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
    rw [hc]
    generalize (∑ i, (x i - (∑ j, x j) / (n + 1)) ^ 2) = S
    field_simp

end Jackknife

end

end Math3.P2
