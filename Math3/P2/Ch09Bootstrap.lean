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
import Mathlib.Probability.CondVar
import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Math3.P2.Ch02SamplingLaws
import Math3.P2.Ch03PointEstimation
import Math3.P2.Ch08RankPermutationTests

/-!
# P2 Chapter 9: the bootstrap

This module states and proves results of Chapter 9 of the volume P2.

* Statistical functionals, the empirical law and plug-in estimates.
* The mean of the plug-in variance.
* Bootstrap samples and the bootstrap distribution, and the number of distinct resamples.
* The bootstrap standard error and bias, percentile intervals and bootstrap-`t` intervals.
* Percentile intervals respect nondecreasing maps.
* The bootstrap of the largest value of a uniform sample fails.
* The parametric bootstrap.
* The jackknife, its removal of the `1/n` bias, and the jackknife of the mean.
* The two errors of the Monte Carlo bootstrap, and the level of a Monte Carlo test.
* The bound for normal laws with close scales.

Not stated here: the consistency of the bootstrap of the mean, and the jackknife of the median.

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

In Lean: for pairwise independent `X_i` in `L²` with one mean and the variance `σ²`, and `n ≥ 2`.
The plug-in variance is `descHatVar`.

Partial: That the plug-in estimate of the variance of `X̄_n` is `σ̂_n²/n` is left out. -/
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

/-- The chance that a resample keeps the value `x_{i₀}`: some index `J_j` is `i₀`. Over the `n^n`
index maps it is `1 - (1 - 1/n)^n ≥ 1 - e^{-1}`. -/
theorem boot_max_count {n : ℕ} (hn : 1 ≤ n) (i₀ : Fin n) :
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

/-- The largest value `x_(n)` of a sample of size `n ≥ 1`. -/
def bootMax {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) : ℝ :=
  univ.sup' (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) x

/-- The law of an i.i.d. sample `X_1, ..., X_n` from the uniform law on `(0, θ)`. -/
def bootUnifSample (θ : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => volume[|Set.Ioo 0 θ]

/-- For a sample with distinct values, the resample keeps the largest value `x_{i₀}` exactly when
some index `J_j` is `i₀`. -/
theorem bootMax_comp_eq_iff {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Function.Injective x)
    {i₀ : Fin n} (hi₀ : bootMax hn x = x i₀) (J : Fin n → Fin n) :
    bootMax hn (x ∘ J) = bootMax hn x ↔ ∃ j, J j = i₀ := by
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ :=
      exists_mem_eq_sup' (⟨⟨0, hn⟩, mem_univ _⟩ : (univ : Finset (Fin n)).Nonempty) (x ∘ J)
    exact ⟨j, hx (by rw [← hi₀, ← h, bootMax, hj, Function.comp_apply])⟩
  · rintro ⟨j, hj⟩
    refine le_antisymm (sup'_le _ _ fun j _ => le_sup' x (mem_univ (J j))) ?_
    rw [hi₀, ← hj]
    exact le_sup' (x ∘ J) (mem_univ j)

/-- The law of `n(θ - X_(n))` for an i.i.d. sample from the uniform law on `(0, θ)`:
`P(n(θ - X_(n)) ≤ t) = 1 - (1 - t/(nθ))^n` for `0 ≤ t ≤ nθ`. -/
theorem boot_unif_max_law {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 ≤ t)
    (htθ : t ≤ n * θ) :
    bootUnifSample θ n {z | n * (θ - bootMax hn z) ≤ t} =
      ENNReal.ofReal (1 - (1 - t / (n * θ)) ^ n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set c := θ - t / n with hc
  have hc0 : 0 ≤ c := by
    rw [hc, sub_nonneg, div_le_iff₀ hn0]
    linarith
  have hcθ : c ≤ θ := by
    rw [hc]
    linarith [div_nonneg ht hn0.le]
  have hset : {z : Fin n → ℝ | n * (θ - bootMax hn z) ≤ t} =
      (Set.pi Set.univ fun _ => Set.Iio c)ᶜ := by
    ext z
    have : (n : ℝ) * (θ - bootMax hn z) ≤ t ↔ c ≤ bootMax hn z := by
      rw [hc, ← le_div_iff₀' hn0]
      constructor <;> intro h <;> linarith
    change (n : ℝ) * (θ - bootMax hn z) ≤ t ↔ z ∈ (Set.pi Set.univ fun _ => Set.Iio c)ᶜ
    rw [this, bootMax, le_sup'_iff]
    simp
  have hvol : volume (Set.Ioo (0 : ℝ) θ) = ENNReal.ofReal θ := by simp [Real.volume_Ioo]
  have : IsProbabilityMeasure (volume[|Set.Ioo (0 : ℝ) θ]) :=
    cond_isProbabilityMeasure_of_finite (by simp [hvol, hθ]) (by simp [hvol])
  have hone : volume[|Set.Ioo (0 : ℝ) θ] (Set.Iio c) = ENNReal.ofReal (c / θ) := by
    rw [cond_apply measurableSet_Ioo, Set.Ioo_inter_Iio, min_eq_right hcθ, hvol, Real.volume_Ioo,
      sub_zero, ENNReal.ofReal_div_of_pos hθ, ENNReal.div_eq_inv_mul]
  have hq : c / θ = 1 - t / (n * θ) := by
    rw [hc, sub_div, div_self hθ.ne', div_div]
  rw [bootUnifSample, hset,
    prob_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => measurableSet_Iio), Measure.pi_pi,
    prod_const, card_univ, Fintype.card_fin, hone,
    ← ENNReal.ofReal_pow (div_nonneg hc0 hθ.le), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (pow_nonneg (div_nonneg hc0 hθ.le) _), hq]

open Filter Topology in
/-- Let `X_1, ..., X_n` be i.i.d. uniform on `(0, θ)`. For every sample with distinct values,
`P*(X*_(n) = X_(n)) = 1 - (1 - 1/n)^n ≥ 1 - e^{-1}`, and this probability tends to
`1 - e^{-1}`. The true law of `n(θ - X_(n))` has no atom: for `0 ≤ t ≤ nθ`,
`P(n(θ - X_(n)) ≤ t) = 1 - (1 - t/(nθ))^n → 1 - e^{-t/θ}`. So the bootstrap distribution
function of `n(X_(n) - X*_(n))` differs from the true distribution function of `n(θ - X_(n))` by
at least `1 - e^{-1}` at the point `0`, for every `n`.

In Lean: `P*` is the share of the `n^n` index maps `J`, with the resample `x ∘ J`. The true law
is `bootUnifSample θ n`. The limits are those of the two formulas, over the sample size `m`. -/
@[book "thm:boot-max-fails"]
theorem boot_max_fails {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Function.Injective x) {θ : ℝ}
    (hθ : 0 < θ) :
    (#(univ.filter fun J : Fin n → Fin n => bootMax hn (x ∘ J) = bootMax hn x) : ℝ) / n ^ n =
        1 - (1 - 1 / n) ^ n ∧
      1 - Real.exp (-1) ≤ 1 - (1 - 1 / n) ^ n ∧
      Tendsto (fun m : ℕ => 1 - (1 - 1 / (m : ℝ)) ^ m) atTop (𝓝 (1 - Real.exp (-1))) ∧
      (∀ t, 0 ≤ t → t ≤ n * θ → bootUnifSample θ n {z | n * (θ - bootMax hn z) ≤ t} =
        ENNReal.ofReal (1 - (1 - t / (n * θ)) ^ n)) ∧
      (∀ t, Tendsto (fun m : ℕ => 1 - (1 - t / (m * θ)) ^ m) atTop
        (𝓝 (1 - Real.exp (-t / θ)))) ∧
      1 - Real.exp (-1) ≤
        (#(univ.filter fun J : Fin n → Fin n => n * (bootMax hn x - bootMax hn (x ∘ J)) ≤ 0) : ℝ) /
          n ^ n - (bootUnifSample θ n {z | n * (θ - bootMax hn z) ≤ 0}).toReal := by
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_sup'
    (⟨⟨0, hn⟩, mem_univ _⟩ : (univ : Finset (Fin n)).Nonempty) x
  have hfil : (univ.filter fun J : Fin n → Fin n => bootMax hn (x ∘ J) = bootMax hn x) =
      univ.filter fun J : Fin n → Fin n => ∃ j, J j = i₀ :=
    filter_congr fun J _ => bootMax_comp_eq_iff hn hx hi₀ J
  have hc := boot_max_count hn i₀
  rw [← hfil] at hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hfil0 : (univ.filter fun J : Fin n → Fin n => n * (bootMax hn x - bootMax hn (x ∘ J)) ≤ 0) =
      univ.filter fun J : Fin n → Fin n => bootMax hn (x ∘ J) = bootMax hn x := by
    refine filter_congr fun J _ => ?_
    have hle : bootMax hn (x ∘ J) ≤ bootMax hn x :=
      sup'_le _ _ fun j _ => le_sup' x (mem_univ (J j))
    constructor
    · intro h
      refine le_antisymm hle ?_
      by_contra hcon
      have := mul_pos hn0 (sub_pos.mpr (not_le.mp hcon))
      linarith
    · intro h
      rw [h, sub_self, mul_zero]
  refine ⟨hc.1, hc.2, ?_, fun t ht htθ => boot_unif_max_law hn hθ ht htθ, fun t => ?_, ?_⟩
  · refine (tendsto_const_nhds.sub (Real.tendsto_one_add_div_pow_exp (-1))).congr fun m => ?_
    rw [show 1 + -1 / (m : ℝ) = 1 - 1 / m by ring]
  · refine (tendsto_const_nhds.sub (Real.tendsto_one_add_div_pow_exp (-t / θ))).congr fun m => ?_
    rw [show 1 + -t / θ / (m : ℝ) = 1 - t / (m * θ) by ring]
  · rw [hfil0, hc.1, boot_unif_max_law hn hθ le_rfl (by positivity), zero_div, sub_zero, one_pow,
      sub_self, ENNReal.ofReal_zero, ENNReal.toReal_zero, sub_zero]
    exact hc.2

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

/-! ### The two errors of the bootstrap -/

section MonteCarlo

variable {n : ℕ}

/-- The bootstrap estimate `G_n(u) = P*(θ̂* - θ̂ ≤ u)` of `P(θ̂ - θ ≤ u)`. -/
def bootG (s : (Fin n → ℝ) → ℝ) (u : ℝ) (x : Fin n → ℝ) : ℝ :=
  (bootDist s x).real {t | t - s x ≤ u}

open Classical in
/-- The Monte Carlo estimate `Ĝ_B(u) = (1/B) #{b : θ̂_b* - θ̂ ≤ u}`, where the replicate `b`
uses the index map `J b`. -/
def bootGMC {B : ℕ} (s : (Fin n → ℝ) → ℝ) (u : ℝ) (x : Fin n → ℝ)
    (J : Fin B → Fin n → Fin n) : ℝ :=
  (#(univ.filter fun b => J b ∈ {j | s (bootResample x j) - s x ≤ u}) : ℝ) / B

open Classical in
theorem bootG_eq (s : (Fin n → ℝ) → ℝ) (u : ℝ) (x : Fin n → ℝ) :
    bootG s u x = ∑ _j ∈ univ.filter fun j => s (bootResample x j) - s x ≤ u,
      ((n : ℝ) ^ n)⁻¹ := by
  have hA : MeasurableSet {t : ℝ | t - s x ≤ u} :=
    measurableSet_le (measurable_id.sub_const _) measurable_const
  rw [bootG, bootDist, measureReal_ennreal_smul_apply, measureReal_def, _root_.sum_apply,
    ENNReal.toReal_sum fun j _ => measure_ne_top _ _, sum_const, nsmul_eq_mul, mul_comm,
    card_filter]
  push_cast
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [Measure.dirac_apply' _ hA]
    by_cases h : s (bootResample x j) - s x ≤ u
    · rw [ite_eq_left h, Set.indicator_of_mem (show _ ∈ {t : ℝ | t - s x ≤ u} from h)]
      simp
    · rw [ite_eq_right h, Set.indicator_of_notMem (show _ ∉ {t : ℝ | t - s x ≤ u} from h)]
      simp
  · rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q] {B : ℕ}
  {J : Fin B → Ω' → Fin n → Fin n}

theorem bootG_law (hJ : ∀ b, Measurable (J b))
    (hu : ∀ b j, Q.real (J b ⁻¹' {j}) = ((n : ℝ) ^ n)⁻¹) (s : (Fin n → ℝ) → ℝ) (u : ℝ)
    (x : Fin n → ℝ) (b : Fin B) :
    Q.real (J b ⁻¹' {j | s (bootResample x j) - s x ≤ u}) = bootG s u x := by
  classical
  have h1 : J b ⁻¹' {j | s (bootResample x j) - s x ≤ u} =
      ⋃ j ∈ univ.filter fun j => s (bootResample x j) - s x ≤ u, J b ⁻¹' {j} := by
    ext ω
    simp
  rw [h1, measureReal_biUnion_finset ?_ fun j _ => hJ b (measurableSet_singleton j), bootG_eq]
  · exact sum_congr rfl fun j _ => hu b j
  · intro i _ j _ hij
    exact Set.disjoint_left.2 fun ω h2 h3 => hij (h2.symm.trans h3)

theorem bootGMC_moments (hB : 0 < B) (hJ : ∀ b, Measurable (J b)) (hind : iIndepFun J Q)
    (hu : ∀ b j, Q.real (J b ⁻¹' {j}) = ((n : ℝ) ^ n)⁻¹) (s : (Fin n → ℝ) → ℝ) (u : ℝ)
    (x : Fin n → ℝ) :
    ∫ ω, bootGMC s u x (fun b => J b ω) ∂Q = bootG s u x ∧
      variance (fun ω => bootGMC s u x fun b => J b ω) Q =
        bootG s u x * (1 - bootG s u x) / B := by
  classical
  have h := desc_freq_moments hJ hind (A := {j | s (bootResample x j) - s x ≤ u})
    (Set.toFinite _).measurableSet (bootG_law hJ hu s u x) hB
  unfold bootGMC
  convert h using 1

/-- Fix a number `u`. Let `G_n(u) = P*(θ̂* - θ̂ ≤ u)` be the bootstrap estimate of
`P(θ̂ - θ ≤ u)`, and let `Ĝ_B(u) = (1/B) #{b : θ̂_b* - θ̂ ≤ u}` be its Monte Carlo estimate.
Given the data, `E(Ĝ_B(u) | data) = G_n(u)` and
`Var(Ĝ_B(u) | data) = G_n(u)(1 - G_n(u))/B ≤ 1/(4B)`. Over the random data,
`Var Ĝ_B(u) = Var G_n(u) + (1/B) E[G_n(u)(1 - G_n(u))]`.

In Lean: the index maps `J_1, ..., J_B` of the resamples are independent and uniform on the
`n^n` maps, on a probability space `Ω'`. The first part is for fixed data `x`. In the second
part the data `X` live on another space `Ω`, and the pair has the product law. -/
@[book "prop:boot-mc-error"]
theorem boot_mc_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : 0 < B) (hJ : ∀ b, Measurable (J b)) (hind : iIndepFun J Q)
    (hu : ∀ b j, Q.real (J b ⁻¹' {j}) = ((n : ℝ) ^ n)⁻¹) {s : (Fin n → ℝ) → ℝ}
    (hs : Measurable s) (u : ℝ) {X : Ω → Fin n → ℝ} (hX : Measurable X) :
    (∀ x, ∫ ω, bootGMC s u x (fun b => J b ω) ∂Q = bootG s u x ∧
      variance (fun ω => bootGMC s u x fun b => J b ω) Q =
        bootG s u x * (1 - bootG s u x) / B ∧
      bootG s u x * (1 - bootG s u x) / B ≤ 1 / (4 * B)) ∧
    variance (fun p : Ω × Ω' => bootGMC s u (X p.1) fun b => J b p.2) (P.prod Q) =
      variance (fun ω => bootG s u (X ω)) P +
        1 / B * ∫ ω, bootG s u (X ω) * (1 - bootG s u (X ω)) ∂P := by
  classical
  have hB0 : (0 : ℝ) < B := Nat.cast_pos.2 hB
  have hm := bootGMC_moments hB hJ hind hu s u
  refine ⟨fun x => ⟨(hm x).1, (hm x).2, ?_⟩, ?_⟩
  · rw [div_le_div_iff₀ hB0 (by positivity)]
    nlinarith [mul_nonneg hB0.le (sq_nonneg (1 - 2 * bootG s u x))]
  -- measurability
  have hsj : ∀ j : Fin n → Fin n, MeasurableSet {ω | s (bootResample (X ω) j) - s (X ω) ≤ u} := by
    intro j
    refine measurableSet_le (Measurable.sub ?_ (hs.comp hX)) measurable_const
    exact hs.comp (Measurable.of_eval fun i => (measurable_pi_apply (j i)).comp hX)
  have hGm : Measurable fun ω => bootG s u (X ω) := by
    simp only [bootG_eq, sum_filter]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite (hsj j) measurable_const
      measurable_const
  have hset : ∀ b, MeasurableSet
      {p : Ω × Ω' | J b p.2 ∈ {j | s (bootResample (X p.1) j) - s (X p.1) ≤ u}} := by
    intro b
    have e : {p : Ω × Ω' | J b p.2 ∈ {j | s (bootResample (X p.1) j) - s (X p.1) ≤ u}} =
        ⋃ j : Fin n → Fin n, {ω | s (bootResample (X ω) j) - s (X ω) ≤ u} ×ˢ (J b ⁻¹' {j}) := by
      ext p
      simp
    rw [e]
    exact MeasurableSet.iUnion fun j => (hsj j).prod (hJ b (measurableSet_singleton j))
  have hMm : Measurable fun p : Ω × Ω' => bootGMC s u (X p.1) fun b => J b p.2 := by
    simp only [bootGMC, card_filter]
    push_cast
    exact (Finset.measurable_sum _ fun b _ => Measurable.ite (hset b) measurable_const
      measurable_const).div_const _
  -- bounds
  have hG01 : ∀ x, 0 ≤ bootG s u x ∧ bootG s u x ≤ 1 := by
    intro x
    rw [← bootG_law hJ hu s u x ⟨0, hB⟩]
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hM01 : ∀ x (K : Fin B → Fin n → Fin n), 0 ≤ bootGMC s u x K ∧ bootGMC s u x K ≤ 1 := by
    intro x K
    refine ⟨by unfold bootGMC; positivity, ?_⟩
    rw [bootGMC, div_le_one hB0]
    exact_mod_cast (card_filter_le _ _).trans (by simp)
  have hsq1 : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ‖a ^ 2‖ ≤ 1 := by
    intro a h0 h1
    rw [Real.norm_of_nonneg (sq_nonneg a)]
    exact pow_le_one₀ h0 h1
  have hn1 : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ‖a‖ ≤ 1 := by
    intro a h0 h1
    rwa [Real.norm_of_nonneg h0]
  have hGi : Integrable (fun ω => bootG s u (X ω)) P :=
    Integrable.of_bound hGm.aestronglyMeasurable 1
      (ae_of_all _ fun ω => hn1 _ (hG01 _).1 (hG01 _).2)
  have hG2i : Integrable (fun ω => bootG s u (X ω) ^ 2) P :=
    Integrable.of_bound (hGm.pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun ω => hsq1 _ (hG01 _).1 (hG01 _).2)
  have hMi : Integrable (fun p : Ω × Ω' => bootGMC s u (X p.1) fun b => J b p.2) (P.prod Q) :=
    Integrable.of_bound hMm.aestronglyMeasurable 1
      (ae_of_all _ fun p => hn1 _ (hM01 _ _).1 (hM01 _ _).2)
  have hM2i : Integrable (fun p : Ω × Ω' => (bootGMC s u (X p.1) fun b => J b p.2) ^ 2)
      (P.prod Q) :=
    Integrable.of_bound (hMm.pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun p => hsq1 _ (hM01 _ _).1 (hM01 _ _).2)
  have hGL : MemLp (fun ω => bootG s u (X ω)) 2 P :=
    MemLp.of_bound hGm.aestronglyMeasurable 1
      (ae_of_all _ fun ω => hn1 _ (hG01 _).1 (hG01 _).2)
  have hML : MemLp (fun p : Ω × Ω' => bootGMC s u (X p.1) fun b => J b p.2) 2 (P.prod Q) :=
    MemLp.of_bound hMm.aestronglyMeasurable 1
      (ae_of_all _ fun p => hn1 _ (hM01 _ _).1 (hM01 _ _).2)
  -- the first two moments
  have hsec : ∀ x, ∫ ω, (bootGMC s u x fun b => J b ω) ^ 2 ∂Q =
      bootG s u x * (1 - bootG s u x) / B + bootG s u x ^ 2 := by
    intro x
    have hJm : Measurable fun ω => bootGMC s u x fun b => J b ω := by
      simp only [bootGMC, card_filter]
      push_cast
      exact (Finset.measurable_sum _ fun b _ => Measurable.ite
        (hJ b (Set.toFinite _).measurableSet) measurable_const measurable_const).div_const _
    have hL : MemLp (fun ω => bootGMC s u x fun b => J b ω) 2 Q :=
      MemLp.of_bound hJm.aestronglyMeasurable 1
        (ae_of_all _ fun ω => hn1 _ (hM01 _ _).1 (hM01 _ _).2)
    have h1 := variance_eq_sub hL
    rw [(hm x).1, (hm x).2] at h1
    have h2 : ∫ ω, (bootGMC s u x fun b => J b ω) ^ 2 ∂Q =
        ∫ ω, ((fun ω => bootGMC s u x fun b => J b ω) ^ 2) ω ∂Q := rfl
    rw [h2, h1]
    ring
  have e1 : ∫ p : Ω × Ω', bootGMC s u (X p.1) (fun b => J b p.2) ∂(P.prod Q) =
      ∫ ω, bootG s u (X ω) ∂P := by
    rw [integral_prod _ hMi]
    exact integral_congr_ae (ae_of_all _ fun ω => (hm (X ω)).1)
  have e2 : ∫ p : Ω × Ω', (bootGMC s u (X p.1) fun b => J b p.2) ^ 2 ∂(P.prod Q) =
      1 / B * ∫ ω, bootG s u (X ω) * (1 - bootG s u (X ω)) ∂P +
        ∫ ω, bootG s u (X ω) ^ 2 ∂P := by
    rw [integral_prod _ hM2i, ← integral_const_mul, ← integral_add ?_ hG2i]
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      rw [hsec]
      ring
    · have h3 := (hGi.sub hG2i).const_mul (1 / (B : ℝ))
      refine h3.congr (ae_of_all _ fun ω => ?_)
      simp only [Pi.sub_apply]
      ring
  have v1 := variance_eq_sub hML
  have v2 := variance_eq_sub hGL
  have e3 : ∫ p : Ω × Ω', ((fun p : Ω × Ω' => bootGMC s u (X p.1) fun b => J b p.2) ^ 2) p
      ∂(P.prod Q) = ∫ p : Ω × Ω', (bootGMC s u (X p.1) fun b => J b p.2) ^ 2 ∂(P.prod Q) := rfl
  have e4 : ∫ ω, ((fun ω => bootG s u (X ω)) ^ 2) ω ∂P = ∫ ω, bootG s u (X ω) ^ 2 ∂P := rfl
  rw [v1, v2, e3, e4, e1, e2]
  ring

end MonteCarlo

/-! ### Normal laws with close scales -/

section Scale

theorem boot_pdf_bound (v : ℝ) :
    |v| * gaussianPDFReal 0 1 v ≤ (√(2 * Real.pi * Real.exp 1))⁻¹ := by
  have h1 : |v| ≤ Real.exp ((v ^ 2 - 1) / 2) := by
    have h2 := Real.add_one_le_exp ((v ^ 2 - 1) / 2)
    have h3 := sq_nonneg (|v| - 1)
    rw [sub_sq, sq_abs] at h3
    linarith
  have h4 : (√(Real.exp 1))⁻¹ = Real.exp (-1 / 2) := by
    rw [← Real.exp_half, ← Real.exp_neg]
    congr 1
    ring
  rw [Real.sqrt_mul (by positivity), mul_inv, h4, gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |v| * Real.exp (-v ^ 2 / 2) ≤ Real.exp ((v ^ 2 - 1) / 2) * Real.exp (-v ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = Real.exp (-1 / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring

theorem boot_cdf_sub {a b M : ℝ} (hab : a ≤ b)
    (hM : ∀ x ∈ Set.Ioc a b, gaussianPDFReal 0 1 x ≤ M) :
    cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a ≤ (b - a) * M := by
  have h1 : cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a =
      (gaussianReal 0 1).real (Set.Ioc a b) := by
    rw [cdf_eq_real, cdf_eq_real, ← Set.Iic_sdiff_Iic,
      measureReal_sdiff (Set.Iic_subset_Iic.2 hab) measurableSet_Iic]
  have h2 : (gaussianReal 0 1).real (Set.Ioc a b) =
      ∫ x in Set.Ioc a b, gaussianPDFReal 0 1 x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero]
    exact ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)
  have h3 : ∫ x in Set.Ioc a b, gaussianPDFReal 0 1 x ≤ ∫ _ in Set.Ioc a b, M :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const (by simp)) measurableSet_Ioc hM
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab] at h3
  rw [h1, h2]
  exact h3

theorem boot_cdf_scale {r : ℝ} (hr : 1 ≤ r) (v : ℝ) :
    |cdf (gaussianReal 0 1) (r * v) - cdf (gaussianReal 0 1) v| ≤
      (r - 1) * (√(2 * Real.pi * Real.exp 1))⁻¹ := by
  have hpdf : ∀ x, |v| ≤ |x| → gaussianPDFReal 0 1 x ≤ gaussianPDFReal 0 1 v := by
    intro x hx
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have := sq_le_sq.2 hx
    linarith
  have hb := mul_le_mul_of_nonneg_left (boot_pdf_bound v) (sub_nonneg.2 hr)
  have hmono := monotone_cdf (gaussianReal 0 1)
  rcases le_total 0 v with hv | hv
  · have h1 : v ≤ r * v := le_mul_of_one_le_left hv hr
    have h2 := boot_cdf_sub h1 (M := gaussianPDFReal 0 1 v) fun x hx =>
      hpdf x (abs_le_abs_of_nonneg hv hx.1.le)
    rw [abs_of_nonneg (sub_nonneg.2 (hmono h1))]
    rw [abs_of_nonneg hv] at hb
    refine (h2.trans_eq ?_).trans hb
    ring
  · have h1 : r * v ≤ v := by nlinarith
    have h2 := boot_cdf_sub h1 (M := gaussianPDFReal 0 1 v) fun x hx =>
      hpdf x (abs_le_abs_of_nonpos hv hx.2)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono h1))]
    rw [abs_of_nonpos hv] at hb
    refine (h2.trans_eq ?_).trans hb
    ring

/-- For `c > 0`, `sup_u |Φ(cu) - Φ(u)| ≤ |c - 1| / (min(1, c) √(2πe))`.

In Lean: `Φ` is the distribution function of `N(0, 1)`. The first part is the inequality for
each `u`, and the second is the one for the supremum. -/
@[book "lem:boot-normal-scale"]
theorem boot_normal_scale {c : ℝ} (hc : 0 < c) :
    (∀ u, |cdf (gaussianReal 0 1) (c * u) - cdf (gaussianReal 0 1) u| ≤
      |c - 1| / (min 1 c * √(2 * Real.pi * Real.exp 1))) ∧
    ⨆ u, |cdf (gaussianReal 0 1) (c * u) - cdf (gaussianReal 0 1) u| ≤
      |c - 1| / (min 1 c * √(2 * Real.pi * Real.exp 1)) := by
  have h : ∀ u, |cdf (gaussianReal 0 1) (c * u) - cdf (gaussianReal 0 1) u| ≤
      |c - 1| / (min 1 c * √(2 * Real.pi * Real.exp 1)) := by
    intro u
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
    rcases le_total 1 c with h1 | h1
    · rw [min_eq_left h1, abs_of_nonneg (sub_nonneg.2 h1), inv_one, mul_one]
      exact boot_cdf_scale h1 u
    · have h2 := boot_cdf_scale ((one_le_inv₀ hc).2 h1) (c * u)
      rw [inv_mul_cancel_left₀ hc.ne', abs_sub_comm] at h2
      rw [min_eq_right h1, abs_sub_comm c 1, abs_of_nonneg (sub_nonneg.2 h1)]
      refine h2.trans_eq ?_
      have h3 : (1 - c) * c⁻¹ = c⁻¹ - 1 := by rw [sub_mul, mul_inv_cancel₀ hc.ne', one_mul]
      rw [h3]
  exact ⟨h, ciSup_le h⟩

end Scale

/-! ### The level of a Monte Carlo test -/

theorem boot_rank_count {N m : ℕ} (hm : m ≤ N) {z : Fin N → ℝ} (hz : Function.Injective z) :
    #(univ.filter fun i => #(univ.filter fun j => z i ≤ z j) ≤ m) = m := by
  obtain ⟨ρ, hρ⟩ := perm_rank_equiv (z := fun i => -z i) fun a b h => hz (neg_injective h)
  have h1 : ∀ i, #(univ.filter fun j => z i ≤ z j) = (ρ i).val + 1 := by
    intro i
    rw [← hρ i, permRank]
    congr 1
    ext j
    simp only [mem_filter, neg_le_neg_iff]
  simp only [h1, card_filter]
  rw [Fintype.sum_equiv ρ _ (fun k : Fin N => if k.val + 1 ≤ m then 1 else 0) fun i => rfl,
    Fin.sum_univ_eq_sum_range (fun k => if k + 1 ≤ m then 1 else 0) N, ← card_filter]
  have h2 : (range N).filter (fun k => k + 1 ≤ m) = range m := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [h2, card_range]

/-- Suppose that under `H_0` the variables `T, T_1*, ..., T_B*` are exchangeable and, with
probability 1, distinct. Let `p̂ = (1 + #{b : T_b* ≥ T})/(B + 1)`. Then for every `α ∈ (0, 1)`,
`P_{H_0}(p̂ ≤ α) = ⌊α(B + 1)⌋/(B + 1) ≤ α`.

In Lean: `μ` is the law under `H_0`, `Z 0` is `T`, and `Z (b + 1)` is `T_{b+1}*`. -/
@[book "prop:boot-test-level"]
theorem boot_test_level {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ} {Z : Fin (B + 1) → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) (h : PermExchangeable μ Z)
    (hne : ∀ i j, i ≠ j → μ {ω | Z i ω = Z j ω} = 0) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    μ.real {ω | (1 + #(univ.filter fun b : Fin B => Z 0 ω ≤ Z b.succ ω) : ℝ) / (B + 1) ≤ α} =
        ⌊α * (B + 1)⌋₊ / (B + 1) ∧
      (⌊α * (B + 1)⌋₊ : ℝ) / (B + 1) ≤ α := by
  have hB : (0 : ℝ) < B + 1 := by positivity
  set m := ⌊α * (B + 1)⌋₊ with hm
  have hm1 : (m : ℝ) ≤ α * (B + 1) := Nat.floor_le (by positivity)
  have hmB : m ≤ B + 1 := by
    have : (m : ℝ) ≤ B + 1 := hm1.trans (mul_le_of_le_one_left hB.le h1.le)
    exact_mod_cast this
  refine ⟨?_, (div_le_iff₀ hB).2 hm1⟩
  set A : Fin (B + 1) → Set (Fin (B + 1) → ℝ) := fun i =>
    {z | #(univ.filter fun j => z i ≤ z j) ≤ m} with hA
  have hAm : ∀ i, MeasurableSet (A i) := by
    intro i
    have h2 : Measurable fun z : Fin (B + 1) → ℝ => #(univ.filter fun j => z i ≤ z j) := by
      simp only [card_filter]
      exact Finset.measurable_sum _ fun j _ => Measurable.ite
        (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)) measurable_const
        measurable_const
    exact measurableSet_le h2 measurable_const
  have hset : {ω | (1 + #(univ.filter fun b : Fin B => Z 0 ω ≤ Z b.succ ω) : ℝ) / (B + 1) ≤ α} =
      {ω | (fun i => Z i ω) ∈ A 0} := by
    ext ω
    have h2 : #(univ.filter fun j => Z 0 ω ≤ Z j ω) =
        1 + #(univ.filter fun b : Fin B => Z 0 ω ≤ Z b.succ ω) := by
      rw [card_filter, Fin.sum_univ_succ, ← card_filter, ite_eq_left le_rfl]
    simp only [hA, Set.mem_ofPred_eq, h2, hm]
    rw [div_le_iff₀ hB, Nat.le_floor_iff (by positivity)]
    push_cast
    rfl
  have hsym : ∀ i, μ.real {ω | (fun i => Z i ω) ∈ A i} = μ.real {ω | (fun i => Z i ω) ∈ A 0} := by
    intro i
    rw [← perm_exch_measure h hZ (Equiv.swap 0 i) (hAm 0)]
    congr 1
    ext ω
    simp only [hA, Set.mem_ofPred_eq, Function.comp_apply, Equiv.swap_apply_left, card_filter]
    rw [Equiv.sum_comp (Equiv.swap 0 i) fun j => if Z i ω ≤ Z j ω then 1 else 0]
  have hmeas : ∀ i, MeasurableSet {ω | (fun i => Z i ω) ∈ A i} := fun i =>
    Measurable.of_eval hZ (hAm i)
  have hsum : ∑ i, μ.real {ω | (fun i => Z i ω) ∈ A i} = m := by
    have hint : ∀ i, Integrable ({ω | (fun i => Z i ω) ∈ A i}.indicator (1 : Ω → ℝ)) μ := fun i =>
      (integrable_const (1 : ℝ)).indicator (hmeas i)
    simp only [← integral_indicator_one (hmeas _)]
    rw [← integral_finsetSum _ fun i _ => hint i,
      integral_congr_ae (g := fun _ => (m : ℝ)) ?_, integral_const, probReal_univ, one_smul]
    filter_upwards [perm_ae_injective hne] with ω hω
    have h2 := boot_rank_count hmB hω
    rw [card_filter] at h2
    rw [← h2]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    simp only [Set.indicator_apply, hA, Set.mem_ofPred_eq, Pi.one_apply]
  rw [sum_congr rfl fun i _ => hsym i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [hset, eq_div_iff hB.ne', mul_comm]
  push_cast at hsum
  exact hsum

end

end Math3.P2
