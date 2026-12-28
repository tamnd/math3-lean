/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.CDF
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Math3.Core

/-!
# P3 Chapter 4: The strong law of large numbers

This module states and proves results of Chapter 4 of the volume P3.

* The truncation of a random variable at a level `c`, and its bound.
* The strong law for i.i.d. integrable random variables, by Mathlib's `strong_law_ae`.
* Kronecker's lemma.
* Kolmogorov's maximal inequality, its lower form for bounded variables, and Lévy's inequality for
  symmetric variables.
* The almost sure convergence of `∑ X_n` when `∑ Var X_n < ∞`, and the sufficiency half of the
  three series theorem.
* Kolmogorov's strong law for independent variables with `∑ Var X_n / n² < ∞`.
* The converse of the strong law, and the strong law for nonnegative variables of infinite mean.
* The renewal theorem, the Glivenko-Cantelli theorem, and series with random signs.

Not stated here: the mean and the variance of the limit and the convergence in `L²` in the random
series theorem, the necessity in the three series theorem, the law of the iterated logarithm, and
the three algorithms of the chapter, which are programs and not statements.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Definition (truncation).** Let `X` be a random variable and `c > 0`. The truncation of `X`
at the level `c` is `Y = X 1{|X| ≤ c}`. It is bounded by `c`, so it has all moments, and `Y = X`
on the event `{|X| ≤ c}`.

In Lean: the indicator of the event `{|X| ≤ c}` times `X`. The three facts are
`slawTruncation_abs_le`, `slawTruncation_memLp` and `slawTruncation_eq`. -/
@[book "def:slaw-truncation"]
noncomputable def slawTruncation (X : Ω → ℝ) (c : ℝ) : Ω → ℝ := {ω | |X ω| ≤ c}.indicator X

omit [MeasurableSpace Ω] in
theorem slawTruncation_abs_le (X : Ω → ℝ) {c : ℝ} (hc : 0 < c) (ω : Ω) :
    |slawTruncation X c ω| ≤ c := by
  unfold slawTruncation
  by_cases h : |X ω| ≤ c
  · rw [Set.indicator_of_mem h]
    exact h
  · rw [Set.indicator_of_notMem h, abs_zero]
    exact hc.le

omit [MeasurableSpace Ω] in
theorem slawTruncation_eq (X : Ω → ℝ) (c : ℝ) {ω : Ω} (h : |X ω| ≤ c) :
    slawTruncation X c ω = X ω :=
  Set.indicator_of_mem h _

theorem slawTruncation_memLp [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) {c : ℝ}
    (hc : 0 < c) (p : ℝ≥0∞) : MemLp (slawTruncation X c) p P :=
  MemLp.of_bound
    ((hX.indicator (measurableSet_le (continuous_abs.measurable.comp hX)
      measurable_const)).aestronglyMeasurable) c
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact slawTruncation_abs_le X hc ω)

/-- **Proposition (the strong law by truncation).** Let `X_1, X_2, …` be i.i.d. with
`E[|X_1|] < ∞` and the mean `μ`. Then `S_n / n → μ` almost surely.

In Lean: the sequence is indexed from `0`, so `S_n = X_0 + ⋯ + X_{n-1}`; i.i.d. is `iIndepFun`
with `IdentDistrib (X i) (X 0)`. The proof is Mathlib's `strong_law_ae`, which needs only
pairwise independence. -/
@[book "prop:slaw-iid-truncation"]
theorem slaw_iid_truncation [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hint : Integrable (X 0) P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop (𝓝 P[X 0]) := by
  have h := strong_law_ae X hint (fun _ _ hij ↦ hindep.indepFun hij) hident
  filter_upwards [h] with ω hω
  simpa [div_eq_inv_mul, smul_eq_mul] using hω

/-! ### Kronecker's lemma -/

/-- Summation by parts for Kronecker's lemma: with `u (n + 1) = u n + x n / b n` and `u 0 = 0`,
`x 0 + ⋯ + x n = b n u (n + 1) - ∑_{k < n} (b (k + 1) - b k) u (k + 1)`. -/
theorem slaw_kronecker_abel (b x u : ℕ → ℝ) (hb : ∀ n, b n ≠ 0) (hu0 : u 0 = 0)
    (hu : ∀ n, u (n + 1) = u n + x n / b n) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x k =
      b n * u (n + 1) - ∑ k ∈ Finset.range n, (b (k + 1) - b k) * u (k + 1) := by
  induction n with
  | zero =>
    have h1 : u 1 = x 0 / b 0 := by simpa [hu0] using hu 0
    simp only [zero_add, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, sub_zero, h1]
    rw [mul_div_assoc', mul_div_cancel_left₀ _ (hb 0)]
  | succ n ih =>
    have h : b (n + 1) * (x (n + 1) / b (n + 1)) = x (n + 1) := by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ (hb _)]
    rw [Finset.sum_range_succ x (n + 1), ih,
      Finset.sum_range_succ (fun k ↦ (b (k + 1) - b k) * u (k + 1)) n, hu (n + 1), mul_add, h]
    ring

/-- **Lemma (Kronecker's lemma).** Let `0 < b_1 ≤ b_2 ≤ ⋯` with `b_n → ∞`, and let
`x_1, x_2, …` be real numbers. If `∑_n x_n / b_n` converges, then `(1 / b_n) ∑_{k ≤ n} x_k → 0`.

In Lean: the sequences are indexed from `0`, and the convergence of the series is the convergence
of its partial sums to some `s`. The proof is summation by parts, `slaw_kronecker_abel`, and
Mathlib's `Asymptotics.IsLittleO.sum_range` for the weighted means. -/
@[book "lem:slaw-kronecker"]
theorem slaw_kronecker {b x : ℕ → ℝ} (hb0 : 0 < b 0) (hbm : Monotone b)
    (hbt : Tendsto b atTop atTop) {s : ℝ}
    (hs : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, x k / b k) atTop (𝓝 s)) :
    Tendsto (fun n ↦ (∑ k ∈ Finset.range (n + 1), x k) / b n) atTop (𝓝 0) := by
  have hbpos : ∀ n, 0 < b n := fun n ↦ hb0.trans_le (hbm n.zero_le)
  obtain ⟨u, hu_def⟩ : ∃ u : ℕ → ℝ, u = fun n ↦ ∑ k ∈ Finset.range n, x k / b k := ⟨_, rfl⟩
  have hs' : Tendsto u atTop (𝓝 s) := by rw [hu_def]; exact hs
  have hu : ∀ n, u (n + 1) = u n + x n / b n := fun n ↦ by
    rw [hu_def]; exact Finset.sum_range_succ _ n
  have hu0 : u 0 = 0 := by rw [hu_def]; exact Finset.sum_range_zero _
  have key : ∀ n, (∑ k ∈ Finset.range (n + 1), x k) / b n =
      (u (n + 1) - s) + s * b 0 / b n -
        (∑ k ∈ Finset.range n, (b (k + 1) - b k) * (u (k + 1) - s)) / b n := by
    intro n
    have hbn := (hbpos n).ne'
    have h1 := slaw_kronecker_abel b x u (fun k ↦ (hbpos k).ne') hu0 hu n
    have h2 : ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (u (k + 1) - s) =
        ∑ k ∈ Finset.range n, (b (k + 1) - b k) * u (k + 1) - (b n - b 0) * s := by
      rw [← Finset.sum_range_sub b n, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2]
    field_simp
    ring
  have ht : Tendsto (fun k ↦ u (k + 1) - s) atTop (𝓝 0) := by
    simpa using (hs'.comp (tendsto_add_atTop_nat 1)).sub_const s
  have hsum : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (b (k + 1) - b k)) atTop atTop := by
    simp only [Finset.sum_range_sub]
    exact (tendsto_atTop_add_const_right _ (-b 0) hbt).congr fun n ↦ (sub_eq_add_neg _ _).symm
  have hlo : (fun k ↦ (b (k + 1) - b k) * (u (k + 1) - s)) =o[atTop]
      fun k ↦ b (k + 1) - b k := by
    refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
    filter_upwards [ht.eventually (Metric.closedBall_mem_nhds 0 hε)] with k hk
    rw [dist_zero_right] at hk
    rw [norm_mul]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  have h3 : Tendsto (fun n ↦ (∑ k ∈ Finset.range n, (b (k + 1) - b k) * (u (k + 1) - s)) / b n)
      atTop (𝓝 0) := by
    refine ((hlo.sum_range (fun k ↦ sub_nonneg.2 (hbm k.le_succ)) hsum).trans_isBigO
      ?_).tendsto_div_nhds_zero
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    simp only [Finset.sum_range_sub, one_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (sub_nonneg.2 (hbm n.zero_le)), abs_of_pos (hbpos n)]
    linarith
  have h2 : Tendsto (fun n ↦ s * b 0 / b n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hbt
  refine Tendsto.congr (fun n ↦ (key n).symm) ?_
  simpa only [add_zero, sub_zero] using (ht.add h2).sub h3

/-! ### Kolmogorov's maximal inequality -/

/-- The partial sums `X 0 + ⋯ + X k` of independent integrable variables with mean `0` form a
martingale for the natural filtration of `X`. -/
theorem slaw_martingale [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, StronglyMeasurable (X i)) (hint : ∀ i, Integrable (X i) P)
    (hind : iIndepFun X P) (hmean : ∀ i, P[X i] = 0) :
    Martingale (fun k ↦ ∑ i ∈ Finset.range (k + 1), X i) (Filtration.natural X hX) P := by
  refine martingale_of_condExp_sub_eq_zero_nat (fun k ↦ ?_)
    (fun k ↦ integrable_finsetSum' _ fun i _ ↦ hint i) fun k ↦ ?_
  · have h : (∑ i ∈ Finset.range (k + 1), X i) = fun ω ↦ ∑ i ∈ Finset.range (k + 1), X i ω :=
      funext fun ω ↦ Finset.sum_apply ω _ X
    change StronglyMeasurable[Filtration.natural X hX k] (∑ i ∈ Finset.range (k + 1), X i)
    rw [h]
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_
    exact (Filtration.stronglyAdapted_natural hX i).mono
      ((Filtration.natural X hX).mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  · change P[∑ i ∈ Finset.range (k + 1 + 1), X i - ∑ i ∈ Finset.range (k + 1), X i |
      Filtration.natural X hX k] =ᵐ[P] 0
    rw [Finset.sum_range_succ X (k + 1), add_sub_cancel_left]
    filter_upwards [hind.condExp_natural_ae_eq_of_lt hX k.lt_succ_self] with ω hω
    rw [hω, hmean]
    rfl

/-- For independent variables with mean `0` and finite variances, the mean square of a finite
sum is the sum of the variances. -/
theorem slaw_integral_sq_sum [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hL2 : ∀ i, MemLp (X i) 2 P) (hind : iIndepFun X P) (hmean : ∀ i, P[X i] = 0)
    (s : Finset ℕ) :
    ∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂P = ∑ i ∈ s, variance (X i) P := by
  have h : (fun ω ↦ ∑ i ∈ s, X i ω) = ∑ i ∈ s, X i := funext fun ω ↦ (Finset.sum_apply ω s X).symm
  have hm : P[fun ω ↦ ∑ i ∈ s, X i ω] = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ (hL2 i).integrable one_le_two]
    simp [hmean]
  rw [← variance_of_integral_eq_zero ((memLp_finsetSum s fun i _ ↦ hL2 i).aestronglyMeasurable
    |>.aemeasurable) hm, h]
  exact IndepFun.variance_sum (fun i _ ↦ hL2 i) fun i _ j _ hij ↦ hind.indepFun hij

/-- **Theorem (Kolmogorov's maximal inequality).** Let `X_1, …, X_n` be independent with the
mean `0` and finite variances, and let `S_k = X_1 + ⋯ + X_k`. Then for each `λ > 0`,
`P(max_{k ≤ n} |S_k| ≥ λ) ≤ Var(S_n) / λ² = (1 / λ²) ∑_{k ≤ n} Var(X_k)`.

In Lean: the variables are `X 0, …, X n`, so the book's `n` is `n + 1` here and
`S_{k+1} = X 0 + ⋯ + X k`. The maximum is a `Finset.sup'`. The proof applies Mathlib's Doob
inequality `maximal_ineq` to the submartingale `S_k²`, which is a submartingale by the
conditional Jensen inequality. -/
@[book "thm:slaw-maximal"]
theorem slaw_maximal [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hL2 : ∀ i, MemLp (X i) 2 P) (hind : iIndepFun X P) (hmean : ∀ i, P[X i] = 0) (n : ℕ)
    {l : ℝ} (hl : 0 < l) :
    P.real {ω | l ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ |∑ i ∈ Finset.range (k + 1), X i ω|} ≤
      variance (fun ω ↦ ∑ i ∈ Finset.range (n + 1), X i ω) P / l ^ 2 ∧
    variance (fun ω ↦ ∑ i ∈ Finset.range (n + 1), X i ω) P =
      ∑ i ∈ Finset.range (n + 1), variance (X i) P := by
  have hXs : ∀ i, StronglyMeasurable (X i) := fun i ↦ (hX i).stronglyMeasurable
  have hvar : variance (fun ω ↦ ∑ i ∈ Finset.range (n + 1), X i ω) P =
      ∫ ω, (∑ i ∈ Finset.range (n + 1), X i ω) ^ 2 ∂P := by
    rw [slaw_integral_sq_sum hL2 hind hmean, ← Finset.sum_fn]
    exact IndepFun.variance_sum (fun i _ ↦ hL2 i) fun i _ j _ hij ↦ hind.indepFun hij
  refine ⟨?_, by rw [hvar, slaw_integral_sq_sum hL2 hind hmean]⟩
  have hmart := slaw_martingale hXs (fun i ↦ (hL2 i).integrable one_le_two) hind hmean
  have hM2 : ∀ k, MemLp (∑ i ∈ Finset.range (k + 1), X i) 2 P :=
    fun k ↦ memLp_finsetSum' _ fun i _ ↦ hL2 i
  have hsub : Submartingale (fun k ω ↦ (∑ i ∈ Finset.range (k + 1), X i) ω ^ 2)
      (Filtration.natural X hXs) P := by
    refine ⟨fun k ↦ (hmart.stronglyAdapted k).pow 2, fun i j hij ↦ ?_,
      fun k ↦ (hM2 k).integrable_sq⟩
    filter_upwards [hmart.condExp_ae_eq hij, even_two.convexOn_pow.map_condExp_le_univ
      ((Filtration.natural X hXs).le i) (continuous_pow 2).lowerSemicontinuous
      ((hM2 j).integrable one_le_two) (hM2 j).integrable_sq] with ω h1 h2
    have h1' : P[∑ k ∈ Finset.range (j + 1), X k | Filtration.natural X hXs i] ω =
        (∑ k ∈ Finset.range (i + 1), X k) ω := h1
    have h2' : (P[∑ k ∈ Finset.range (j + 1), X k | Filtration.natural X hXs i] ω) ^ 2 ≤
        P[fun ω ↦ (∑ k ∈ Finset.range (j + 1), X k) ω ^ 2 | Filtration.natural X hXs i] ω := h2
    rw [h1'] at h2'
    exact h2'
  set ε : NNReal := ⟨l ^ 2, by positivity⟩
  have hεl : (ε : ℝ) = l ^ 2 := rfl
  have hset : {ω | l ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ |∑ i ∈ Finset.range (k + 1), X i ω|} =
      {ω | l ^ 2 ≤ (Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one fun k ↦ (∑ i ∈ Finset.range (k + 1), X i) ω ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.sum_apply]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [← sq_le_sq₀ hl.le (abs_nonneg _), sq_abs]
  have hD : (ε : ℝ≥0∞) *
      P {ω | l ^ 2 ≤ (Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one fun k ↦ (∑ i ∈ Finset.range (k + 1), X i) ω ^ 2} ≤
      ENNReal.ofReal (∫ ω in {ω | l ^ 2 ≤
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          fun k ↦ (∑ i ∈ Finset.range (k + 1), X i) ω ^ 2},
        (∑ i ∈ Finset.range (n + 1), X i) ω ^ 2 ∂P) :=
    maximal_ineq hsub (fun k ω ↦ sq_nonneg _) n
  have hI : ∫ ω in {ω | l ^ 2 ≤
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          fun k ↦ (∑ i ∈ Finset.range (k + 1), X i) ω ^ 2},
        (∑ i ∈ Finset.range (n + 1), X i) ω ^ 2 ∂P ≤
      variance (fun ω ↦ ∑ i ∈ Finset.range (n + 1), X i ω) P := by
    refine (setIntegral_le_integral (hM2 n).integrable_sq
      (Eventually.of_forall fun ω ↦ sq_nonneg _)).trans (le_of_eq ?_)
    rw [hvar]
    simp only [Finset.sum_apply]
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.coe_toReal, hεl] at h3
  rw [hset, le_div_iff₀ (by positivity)]
  have h4 : 0 ≤ variance (fun ω ↦ ∑ i ∈ Finset.range (n + 1), X i ω) P := variance_nonneg _ _
  rw [measureReal_def]
  nlinarith [max_le hI h4]

/-! ### Series of independent variables -/

/-- **Theorem (series with summable variances).** Let `X_1, X_2, …` be independent with the mean
`0`, and suppose that `∑_n Var(X_n) < ∞`. Then `∑_n X_n` converges almost surely. Its sum `S`
has the mean `0` and the variance `∑_n Var(X_n)`, and `S_n → S` in `L²`.

In Lean: almost surely the partial sums `X 0 + ⋯ + X (n - 1)` converge. The proof applies
Mathlib's martingale convergence theorem `Submartingale.ae_tendsto_limitProcess` to the partial
sums, which are bounded in `L¹` because `E|S_n| ≤ 1 + E[S_n²] ≤ 1 + ∑_n Var(X_n)`.

Partial: The almost sure convergence of `∑_n X_n` is proved. The mean and the variance of the
sum `S` and the convergence `S_n → S` in `L²` are not proved in Lean. -/
@[book "thm:slaw-variance-series"]
theorem slaw_variance_series [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hL2 : ∀ i, MemLp (X i) 2 P) (hind : iIndepFun X P)
    (hmean : ∀ i, P[X i] = 0) (hvar : Summable fun i ↦ variance (X i) P) :
    ∀ᵐ ω ∂P, ∃ S, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, X i ω) atTop (𝓝 S) := by
  have hXs : ∀ i, StronglyMeasurable (X i) := fun i ↦ (hX i).stronglyMeasurable
  have hmart := slaw_martingale hXs (fun i ↦ (hL2 i).integrable one_le_two) hind hmean
  have hM2 : ∀ k, MemLp (∑ i ∈ Finset.range (k + 1), X i) 2 P :=
    fun k ↦ memLp_finsetSum' _ fun i _ ↦ hL2 i
  have hb : ∀ k, eLpNorm (∑ i ∈ Finset.range (k + 1), X i) 1 P ≤
      ENNReal.ofReal (1 + ∑' i, variance (X i) P) := by
    intro k
    have hint := (hM2 k).integrable one_le_two
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ ω, ‖(∑ i ∈ Finset.range (k + 1), X i) ω‖ ∂P
        ≤ ∫ ω, (1 + (∑ i ∈ Finset.range (k + 1), X i) ω ^ 2) ∂P := by
          refine integral_mono hint.norm ((integrable_const 1).add (hM2 k).integrable_sq)
            fun ω ↦ ?_
          rw [Real.norm_eq_abs]
          nlinarith [sq_abs ((∑ i ∈ Finset.range (k + 1), X i) ω),
            sq_nonneg (|(∑ i ∈ Finset.range (k + 1), X i) ω| - 1)]
      _ = 1 + ∫ ω, (∑ i ∈ Finset.range (k + 1), X i ω) ^ 2 ∂P := by
          rw [integral_add (integrable_const 1) (hM2 k).integrable_sq]
          simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, Finset.sum_apply]
      _ ≤ 1 + ∑' i, variance (X i) P := by
          rw [slaw_integral_sq_sum hL2 hind hmean]
          gcongr
          exact hvar.sum_le_tsum _ fun i _ ↦ variance_nonneg _ _
  have hbdd : ⨆ k, eLpNorm (∑ i ∈ Finset.range (k + 1), X i) 1 P < ∞ :=
    lt_of_le_of_lt (iSup_le hb) ENNReal.ofReal_lt_top
  filter_upwards [hmart.submartingale.ae_tendsto_limitProcess hbdd] with ω hω
  refine ⟨_, (tendsto_add_atTop_iff_nat 1).1 (hω.congr fun n ↦ ?_)⟩
  simp [Finset.sum_apply]

/-- Functions `g_k` applied to the terms of an independent sequence give an independent
sequence. -/
theorem slaw_iIndepFun_comp {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) {g : ℕ → ℝ → ℝ}
    (hg : ∀ k, Measurable (g k)) : iIndepFun (fun k ω ↦ g k (X k ω)) P :=
  hind.comp g hg

omit [MeasurableSpace Ω] in
theorem slawTruncation_id_apply (X : Ω → ℝ) (c : ℝ) (ω : Ω) :
    slawTruncation id c (X ω) = slawTruncation X c ω := by
  unfold slawTruncation
  by_cases h : |X ω| ≤ c
  · rw [Set.indicator_of_mem (show X ω ∈ {x : ℝ | |id x| ≤ c} from h),
      Set.indicator_of_mem (show ω ∈ {ω | |X ω| ≤ c} from h)]
    rfl
  · rw [Set.indicator_of_notMem (show X ω ∉ {x : ℝ | |id x| ≤ c} from h),
      Set.indicator_of_notMem (show ω ∉ {ω | |X ω| ≤ c} from h)]

/-- Kronecker's lemma with the weights `b_k = k + 1`: if `∑_k x_k / (k + 1)` converges, then
`(1 / n) ∑_{k < n} x_k → 0`. -/
theorem slaw_kronecker_succ {x : ℕ → ℝ} {s : ℝ}
    (hs : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, x k / ((k : ℝ) + 1)) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, x k) / n) atTop (𝓝 0) := by
  have hK := slaw_kronecker (b := fun k : ℕ ↦ (k : ℝ) + 1) (x := x) (by norm_num)
    (fun a c h ↦ by dsimp only; exact add_le_add (Nat.cast_le.2 h) le_rfl)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) hs
  refine (tendsto_add_atTop_iff_nat 1).1 (hK.congr fun n ↦ ?_)
  simp only [Nat.cast_add, Nat.cast_one]

/-- **Theorem (Kolmogorov's strong law).** Let `X_1, X_2, …` be independent with finite
variances, and suppose that `∑_n Var(X_n) / n² < ∞`. Then
`(1 / n) ∑_{k ≤ n} (X_k - E[X_k]) → 0` almost surely.

In Lean: the sequence is indexed from `0`, so the book's `X_n` is `X (n - 1)` and the weights are
`1 / (n + 1)²`. The proof applies `slaw_variance_series` to `(X_k - E[X_k]) / (k + 1)` and then
Kronecker's lemma `slaw_kronecker_succ`, the case `b_k = k + 1` of `slaw_kronecker`. -/
@[book "thm:slaw-kolmogorov"]
theorem slaw_kolmogorov [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hL2 : ∀ i, MemLp (X i) 2 P) (hind : iIndepFun X P)
    (hvar : Summable fun n : ℕ ↦ variance (X n) P / ((n : ℝ) + 1) ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (X k ω - P[X k])) / n) atTop
      (𝓝 0) := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → Ω → ℝ, Y = fun k ω ↦ (X k ω - P[X k]) / ((k : ℝ) + 1) :=
    ⟨_, rfl⟩
  have hg : ∀ k : ℕ, Measurable fun x : ℝ ↦ (x - P[X k]) / ((k : ℝ) + 1) :=
    fun k ↦ (measurable_id.sub_const _).div_const _
  have hYind : iIndepFun Y P := by
    have h := slaw_iIndepFun_comp hind hg
    rw [hY]
    exact h
  have hYm : ∀ k, Measurable (Y k) := fun k ↦ by
    rw [hY]
    exact ((hX k).sub_const _).div_const _
  have hYL2 : ∀ k, MemLp (Y k) 2 P := fun k ↦ by
    rw [hY]
    simpa only [div_eq_mul_inv, Pi.sub_apply] using
      ((hL2 k).sub (memLp_const (P[X k]))).mul_const ((k : ℝ) + 1)⁻¹
  have hYmean : ∀ k, P[Y k] = 0 := by
    intro k
    simp only [hY]
    rw [integral_div, integral_sub ((hL2 k).integrable one_le_two) (integrable_const _)]
    simp
  have hYvar : ∀ k, variance (Y k) P = variance (X k) P / ((k : ℝ) + 1) ^ 2 := by
    intro k
    have : Y k = fun ω ↦ ((k : ℝ) + 1)⁻¹ * (X k ω - P[X k]) := by
      funext ω
      simp only [hY]
      rw [div_eq_inv_mul]
    rw [this, variance_const_mul, variance_sub_const (hX k).aestronglyMeasurable, inv_pow,
      inv_mul_eq_div]
  have hsum : Summable fun k ↦ variance (Y k) P := hvar.congr fun k ↦ (hYvar k).symm
  have hconv : ∀ᵐ ω ∂P, ∃ S, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, Y i ω) atTop (𝓝 S) :=
    slaw_variance_series hYm hYL2 hYind hYmean hsum
  refine hconv.mono fun ω hω ↦ ?_
  obtain ⟨S, hS⟩ := hω
  have hS' : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (X k ω - P[X k]) / ((k : ℝ) + 1)) atTop
      (𝓝 S) := by
    simpa only [hY] using hS
  exact slaw_kronecker_succ hS'

/-- **Theorem (Kolmogorov's three series theorem).** Let `X_1, X_2, …` be independent, let
`c > 0`, and let `Y_n = X_n 1{|X_n| ≤ c}`. Then `∑_n X_n` converges almost surely if and only if
the three series (i) `∑_n P(|X_n| > c)`, (ii) `∑_n E[Y_n]`, (iii) `∑_n Var(Y_n)` all converge.
If one of them diverges, then `∑_n X_n` diverges almost surely.

In Lean: the sufficiency. If the three series converge, then almost surely the partial sums of
`∑_n X_n` converge. `Y_n` is `slawTruncation (X n) c`. The proof applies
`slaw_variance_series` to `Y_n - E[Y_n]` and the first Borel-Cantelli lemma to the events
`{|X_n| > c}`.

This is the sufficiency half of the book's theorem `thm:slaw-three-series`, which has no tie here:
the necessity of the three series and the almost sure divergence when one of them diverges are
not proved in Lean. -/
theorem slaw_three_series [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) {c : ℝ} (hc : 0 < c) (h1 : ∑' n, P {ω | c < |X n ω|} ≠ ∞)
    (h2 : ∃ s, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, P[slawTruncation (X k) c]) atTop (𝓝 s))
    (h3 : Summable fun n ↦ variance (slawTruncation (X n) c) P) :
    ∀ᵐ ω ∂P, ∃ S, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 S) := by
  have htm : Measurable (slawTruncation (id : ℝ → ℝ) c) :=
    measurable_id.indicator (measurableSet_le continuous_abs.measurable measurable_const)
  have hg : ∀ k : ℕ, Measurable fun x : ℝ ↦ slawTruncation id c x - P[slawTruncation (X k) c] :=
    fun k ↦ htm.sub_const _
  have hZind : iIndepFun (fun k ω ↦ slawTruncation (X k) c ω - P[slawTruncation (X k) c]) P := by
    have h := slaw_iIndepFun_comp hind hg
    simp only [slawTruncation_id_apply] at h
    exact h
  have hZm : ∀ k, Measurable fun ω ↦ slawTruncation (X k) c ω - P[slawTruncation (X k) c] :=
    fun k ↦ ((hX k).indicator (measurableSet_le (continuous_abs.measurable.comp (hX k))
      measurable_const)).sub_const _
  have hZL2 : ∀ k, MemLp (fun ω ↦ slawTruncation (X k) c ω - P[slawTruncation (X k) c]) 2 P :=
    fun k ↦ (slawTruncation_memLp (hX k) hc 2).sub (memLp_const _)
  have hZmean : ∀ k, P[fun ω ↦ slawTruncation (X k) c ω - P[slawTruncation (X k) c]] = 0 := by
    intro k
    rw [integral_sub ((slawTruncation_memLp (hX k) hc 1).integrable le_rfl) (integrable_const _)]
    simp
  have hZvar : Summable fun k ↦
      variance (fun ω ↦ slawTruncation (X k) c ω - P[slawTruncation (X k) c]) P := by
    simpa only [variance_sub_const ((slawTruncation_memLp (hX _) hc 1).aestronglyMeasurable)]
      using h3
  filter_upwards [slaw_variance_series hZm hZL2 hZind hZmean hZvar, ae_eventually_notMem h1]
    with ω hω hBC
  obtain ⟨S, hS⟩ := hω
  obtain ⟨s, hs⟩ := h2
  obtain ⟨N, hN⟩ := eventually_atTop.1 hBC
  have hd : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (X k ω - slawTruncation (X k) c ω)) atTop
      (𝓝 (∑ k ∈ Finset.range N, (X k ω - slawTruncation (X k) c ω))) := by
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    rw [← Finset.sum_range_add_sum_Ico _ hn, add_eq_left]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' : |X k ω| ≤ c := not_lt.1 (hN k (Finset.mem_Ico.1 hk).1)
    rw [slawTruncation_eq _ _ hk', sub_self]
  refine ⟨_, ((hS.add hs).add hd).congr fun n ↦ ?_⟩
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### Infinite means -/

/-- **Proposition (infinite means).** Let `X_1, X_2, …` be i.i.d. and nonnegative, with
`E[X_1] = ∞`. Then `S_n / n → ∞` almost surely.

In Lean: `E[X_1] = ∞` is `∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂P = ∞`, and `S_n = X 0 + ⋯ + X (n - 1)`.
The proof applies the strong law `slaw_iid_truncation` to `min (X i) m` for each `m`, and lets
`m → ∞` by monotone convergence. -/
@[book "prop:slaw-infinite-mean"]
theorem slaw_infinite_mean [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hnonneg : ∀ i ω, 0 ≤ X i ω) (hinf : ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂P = ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop atTop := by
  have hmin : ∀ m : ℕ, Measurable fun x : ℝ ↦ min x m := fun m ↦ measurable_id.min measurable_const
  have hint : ∀ m : ℕ, Integrable (fun ω ↦ min (X 0 ω) m) P := fun m ↦
    (integrable_const (m : ℝ)).mono' ((hmin m).comp (hX 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hnonneg 0 ω) m.cast_nonneg)]
        exact min_le_right _ _)
  have hlim : ∀ m : ℕ, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, min (X i ω) m) / n)
      atTop (𝓝 (∫ ω, min (X 0 ω) m ∂P)) := fun m ↦
    slaw_iid_truncation (fun i ω ↦ min (X i ω) m) (hint m)
      (hind.comp (fun _ x ↦ min x m) fun _ ↦ hmin m) fun i ↦ (hident i).comp (hmin m)
  have hE : Tendsto (fun m : ℕ ↦ ∫ ω, min (X 0 ω) m ∂P) atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone (fun a b hab ↦ integral_mono (hint a) (hint b)
      fun ω ↦ min_le_min_left _ (Nat.cast_le.2 hab)) fun K ↦ ?_
    by_contra! h
    have h1 : ∀ m : ℕ, ∫⁻ ω, ENNReal.ofReal (min (X 0 ω) m) ∂P ≤ ENNReal.ofReal K := fun m ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint m)
        (Eventually.of_forall fun ω ↦ le_min (hnonneg 0 ω) m.cast_nonneg)]
      exact ENNReal.ofReal_le_ofReal (h m).le
    have h2 : ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂P =
        ⨆ m : ℕ, ∫⁻ ω, ENNReal.ofReal (min (X 0 ω) m) ∂P := by
      have hmono : Monotone fun (m : ℕ) ω ↦ ENNReal.ofReal (min (X 0 ω) m) :=
        fun a b hab ω ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hab))
      rw [← lintegral_iSup (f := fun (m : ℕ) ω ↦ ENNReal.ofReal (min (X 0 ω) m))
        (fun m ↦ ENNReal.measurable_ofReal.comp ((hmin m).comp (hX 0))) hmono]
      congr 1
      funext ω
      refine le_antisymm ?_ (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
      obtain ⟨m, hm⟩ := exists_nat_ge (X 0 ω)
      exact le_iSup_of_le m (by rw [min_eq_left hm])
    have h3 := iSup_le h1
    rw [← h2, hinf] at h3
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h3)
  filter_upwards [ae_all_iff.2 hlim] with ω hω
  refine tendsto_atTop.2 fun K ↦ ?_
  obtain ⟨m, hm⟩ := (tendsto_atTop.1 hE (K + 1)).exists
  filter_upwards [(hω m).eventually (lt_mem_nhds (by linarith : K < ∫ ω, min (X 0 ω) m ∂P))]
    with n hn
  refine hn.le.trans ?_
  gcongr with i _
  exact min_le_left _ _

/-! ### The converse of the strong law -/

/-- A real `y ≥ 0` is at most `k (1 + N)`, where `N` counts the `n` with `k (n + 1) ≤ y`. -/
theorem slaw_ofReal_le_tsum {k y : ℝ} (hk : 0 < k) (hy : 0 ≤ y) :
    ENNReal.ofReal y ≤ ENNReal.ofReal k *
      (1 + ∑' n : ℕ, {x : ℝ | k * (n + 1) ≤ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊y / k⌋₊ := ⟨_, rfl⟩
  have h1 : y < k * (N + 1) := by
    have := Nat.lt_floor_add_one (y / k)
    rw [← hN, div_lt_iff₀ hk] at this
    linarith
  have hone : ∀ n ∈ Finset.range N,
      {x : ℝ | k * (n + 1) ≤ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) y = 1 := by
    intro n hn
    refine Set.indicator_of_mem ?_ _
    have hn' : (n : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hn
    have hNy : (N : ℝ) ≤ y / k := hN ▸ Nat.floor_le (div_nonneg hy hk.le)
    rw [le_div_iff₀ hk] at hNy
    change k * (n + 1) ≤ y
    nlinarith [mul_le_mul_of_nonneg_left hn' hk.le]
  have h2 : (N : ℝ≥0∞) ≤
      ∑' n : ℕ, {x : ℝ | k * (n + 1) ≤ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) y :=
    calc (N : ℝ≥0∞) = ∑ n ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
      _ = ∑ n ∈ Finset.range N, {x : ℝ | k * (n + 1) ≤ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) y :=
        (Finset.sum_congr rfl hone).symm
      _ ≤ _ := sum_le_tsum _
  calc ENNReal.ofReal y ≤ ENNReal.ofReal (k * (N + 1)) := ENNReal.ofReal_le_ofReal h1.le
    _ = ENNReal.ofReal k * (1 + N) := by
      rw [ENNReal.ofReal_mul hk.le, add_comm (1 : ℝ≥0∞), ENNReal.ofReal_add (Nat.cast_nonneg _)
        zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    _ ≤ _ := by gcongr

/-- `E[Y] ≤ k (1 + ∑_n P(Y ≥ k (n + 1)))` for a random variable `Y ≥ 0` and `k > 0`. -/
theorem slaw_lintegral_le_tsum {Y : Ω → ℝ} (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) {k : ℝ}
    (hk : 0 < k) [IsProbabilityMeasure P] :
    ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P ≤
      ENNReal.ofReal k * (1 + ∑' n : ℕ, P {ω | k * (n + 1) ≤ Y ω}) := by
  have hs : ∀ n : ℕ, MeasurableSet {x : ℝ | k * (n + 1) ≤ x} := fun n ↦ measurableSet_Ici
  calc ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal k * (1 + ∑' n : ℕ,
          {x : ℝ | k * (n + 1) ≤ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Y ω)) ∂P :=
        lintegral_mono fun ω ↦ slaw_ofReal_le_tsum hk (hY0 ω)
    _ = ENNReal.ofReal k * (1 + ∑' n : ℕ, P {ω | k * (n + 1) ≤ Y ω}) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
        lintegral_tsum (f := fun (n : ℕ) ω ↦
          {x : ℝ | k * (n + 1) ≤ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Y ω))
          fun n ↦ ((measurable_const.indicator (hs n)).comp hY).aemeasurable]
      congr 3
      funext n
      rw [lintegral_indicator_const_comp hY (hs n), one_mul]
      rfl

/-- **Theorem (converse of the strong law).** Let `X_1, X_2, …` be i.i.d. with `E[|X_1|] = ∞`.
Then `limsup_{n → ∞} |S_n| / n = ∞` almost surely.

In Lean: `E[|X_1|] = ∞` is `¬ Integrable (X 0) P` for a measurable `X 0`, and the `limsup` is
infinite when `|S_n| / n > K` for infinitely many `n`, for each `K`. The proof sums the tail
bound `slaw_lintegral_le_tsum`, uses the second Borel-Cantelli lemma `measure_limsup_eq_one`
for the events `|X_n| ≥ k (n + 1)`, and `X_n = S_{n+1} - S_n`. -/
@[book "thm:slaw-converse"]
theorem slaw_converse [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hinf : ¬ Integrable (X 0) P) :
    ∀ᵐ ω ∂P, ∀ K : ℝ, ∃ᶠ n in atTop, K < |∑ i ∈ Finset.range n, X i ω| / n := by
  have hinf' : ∫⁻ ω, ENNReal.ofReal |X 0 ω| ∂P = ∞ := by
    by_contra h
    exact hinf ⟨(hX 0).aestronglyMeasurable,
      (hasFiniteIntegral_iff_norm _).2 (lt_top_iff_ne_top.2 h)⟩
  have hio : ∀ k : ℕ, ∀ᵐ ω ∂P, ∃ᶠ n in atTop, ((k : ℝ) + 1) * (n + 1) ≤ |X n ω| := by
    intro k
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hB : ∀ n : ℕ, MeasurableSet {x : ℝ | ((k : ℝ) + 1) * (n + 1) ≤ |x|} :=
      fun n ↦ measurableSet_le measurable_const continuous_abs.measurable
    have hAm : ∀ n, MeasurableSet (X n ⁻¹' {x : ℝ | ((k : ℝ) + 1) * (n + 1) ≤ |x|}) :=
      fun n ↦ hX n (hB n)
    have hAind : iIndepSet (fun n ↦ X n ⁻¹' {x : ℝ | ((k : ℝ) + 1) * (n + 1) ≤ |x|}) P :=
      (iIndepSet_iff_meas_biInter hAm).2 fun s ↦
        hind.measure_inter_preimage_eq_mul s fun n _ ↦ hB n
    have hAsum : ∑' n, P (X n ⁻¹' {x : ℝ | ((k : ℝ) + 1) * (n + 1) ≤ |x|}) = ∞ := by
      rw [tsum_congr fun n ↦ (hident n).measure_mem_eq (hB n)]
      have h := slaw_lintegral_le_tsum (P := P) (Y := fun ω ↦ |X 0 ω|)
        (continuous_abs.measurable.comp (hX 0)) (fun ω ↦ abs_nonneg _) hk
      rw [hinf'] at h
      by_contra h'
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
        ⟨ENNReal.one_lt_top, lt_top_iff_ne_top.2 h'⟩)).not_ge h
    have hlim := measure_limsup_eq_one hAm hAind hAsum
    have hset : {ω | ∃ᶠ n in atTop, ((k : ℝ) + 1) * (n + 1) ≤ |X n ω|} =
        limsup (fun n ↦ X n ⁻¹' {x : ℝ | ((k : ℝ) + 1) * (n + 1) ≤ |x|}) atTop := by
      ext ω
      rw [mem_limsup_iff_frequently_mem]
      exact Iff.rfl
    have hnm : NullMeasurableSet {ω | ∃ᶠ n in atTop, ((k : ℝ) + 1) * (n + 1) ≤ |X n ω|} P := by
      rw [hset]
      exact (MeasurableSet.measurableSet_limsup hAm).nullMeasurableSet
    rw [ae_iff_measure_eq hnm, hset, hlim, measure_univ]
  filter_upwards [ae_all_iff.2 hio] with ω hω
  intro K
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * K)
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, ∀ m, S m = ∑ i ∈ Finset.range m, X i ω := ⟨_, fun _ ↦ rfl⟩
  simp only [← hS]
  have hS0 : S 0 = 0 := by simp [hS]
  refine frequently_atTop.2 fun N ↦ ?_
  obtain ⟨n, hnN, hn⟩ := frequently_atTop.1 (hω k) N
  have htri : |X n ω| ≤ |S (n + 1)| + |S n| := by
    rw [show X n ω = S (n + 1) - S n by simp [hS, Finset.sum_range_succ]]
    exact abs_sub _ _
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hkK : 2 * K * (n + 1) < k * (n + 1) := mul_lt_mul_of_pos_right hk hn1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  by_cases h : ((k : ℝ) + 1) * (n + 1) ≤ 2 * |S (n + 1)|
  · refine ⟨n + 1, by omega, ?_⟩
    rw [lt_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  · push Not at h
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [hS0, abs_zero, add_zero] at htri
      simp only [Nat.cast_zero, zero_add, mul_one] at hn h htri
      linarith [abs_nonneg (S 1)]
    · refine ⟨n, hnN, ?_⟩
      have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
      have hkK' : 2 * K * n < k * n := mul_lt_mul_of_pos_right hk hn0'
      rw [lt_div_iff₀ hn0']
      nlinarith

/-- The convergence half of `slaw_rademacher`, by `slaw_variance_series`. -/
theorem slaw_rademacher_conv [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} (hε : ∀ n, Measurable (ε n))
    (hind : iIndepFun ε P) (hsign : ∀ n ω, ε n ω = 1 ∨ ε n ω = -1)
    (hfair : ∀ n, P {ω | ε n ω = 1} = 1 / 2) {a : ℕ → ℝ} (ha : Summable fun n ↦ a n ^ 2) :
    ∀ᵐ ω ∂P, ∃ S, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ε k ω * a k) atTop (𝓝 S) := by
  have hsq : ∀ n ω, ε n ω ^ 2 = 1 := fun n ω ↦ by rcases hsign n ω with h | h <;> simp [h]
  have hL2 : ∀ n, MemLp (ε n) 2 P := fun n ↦ MemLp.of_bound (hε n).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by rcases hsign n ω with h | h <;> simp [h])
  have hmean : ∀ n, P[ε n] = 0 := by
    intro n
    have hs : MeasurableSet {ω | ε n ω = 1} := hε n (measurableSet_singleton 1)
    have h1 : ∀ ω, ε n ω = 2 * {ω | ε n ω = 1}.indicator (1 : Ω → ℝ) ω - 1 := by
      intro ω
      rcases hsign n ω with h | h
      · rw [Set.indicator_of_mem (show ω ∈ {ω | ε n ω = 1} from h)]
        norm_num [h]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | ε n ω = 1} by
          simp only [Set.mem_ofPred_eq, h]; norm_num)]
        norm_num [h]
    rw [integral_congr_ae (Eventually.of_forall h1),
      integral_sub (f := fun ω ↦ 2 * {ω | ε n ω = 1}.indicator (1 : Ω → ℝ) ω)
        (g := fun _ ↦ (1 : ℝ)) (((integrable_const (1 : ℝ)).indicator hs).const_mul 2)
        (integrable_const 1),
      integral_const_mul, integral_indicator_one hs]
    simp [measureReal_def, hfair n]
  have hYind : iIndepFun (fun k ω ↦ ε k ω * a k) P :=
    hind.comp (fun k x ↦ x * a k) fun k ↦ measurable_id.mul_const _
  have hYm : ∀ k, Measurable fun ω ↦ ε k ω * a k := fun k ↦ (hε k).mul_const _
  have hYL2 : ∀ k, MemLp (fun ω ↦ ε k ω * a k) 2 P := fun k ↦ (hL2 k).mul_const _
  have hYmean : ∀ k, P[fun ω ↦ ε k ω * a k] = 0 := fun k ↦ by
    rw [integral_mul_const, hmean, zero_mul]
  have hYvar : ∀ k, variance (fun ω ↦ ε k ω * a k) P = a k ^ 2 := by
    intro k
    rw [variance_mul_const, variance_of_integral_eq_zero (hε k).aemeasurable (hmean k)]
    simp [hsq]
  exact slaw_variance_series hYm hYL2 hYind hYmean (by simpa [hYvar] using ha)

/-- The deterministic step of `slaw_renewal`: if `S_0 = 0` and `S_n / n → μ > 0`, then the last
index `N_t` with `S_{N_t} ≤ t` satisfies `N_t / t → 1 / μ`. -/
theorem slaw_renewal_det {S : ℕ → ℝ} (hS0 : S 0 = 0) {μ : ℝ} (hμ : 0 < μ)
    (hlim : Tendsto (fun n : ℕ ↦ S n / n) atTop (𝓝 μ)) :
    Tendsto (fun t : ℝ ↦ (sSup {n : ℕ | S n ≤ t} : ℕ) / t) atTop (𝓝 μ⁻¹) := by
  have hev : ∀ᶠ n : ℕ in atTop, μ / 2 * n ≤ S n := by
    filter_upwards [hlim.eventually (lt_mem_nhds (half_lt_self hμ)), eventually_gt_atTop 0]
      with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [lt_div_iff₀ hn0'] at hn
    linarith
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hev
  have hbdd : ∀ t : ℝ, BddAbove {n : ℕ | S n ≤ t} := by
    intro t
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * t / μ)
    refine ⟨max n0 m, fun n (hn : S n ≤ t) ↦ ?_⟩
    by_contra h
    push Not at h
    have h1 := hn0 n (le_of_lt (lt_of_le_of_lt (le_max_left _ _) h))
    have h2 : (m : ℝ) < n := by exact_mod_cast lt_of_le_of_lt (le_max_right _ _) h
    rw [div_lt_iff₀ hμ] at hm
    nlinarith [mul_lt_mul_of_pos_left h2 hμ]
  set N : ℝ → ℕ := fun t ↦ sSup {n : ℕ | S n ≤ t} with hN
  have hmem : ∀ t, 0 ≤ t → S (N t) ≤ t := fun t ht ↦
    Nat.sSup_mem ⟨0, show S 0 ≤ t by rw [hS0]; exact ht⟩ (hbdd t)
  have hnot : ∀ t, t < S (N t + 1) := fun t ↦
    not_le.1 (notMem_of_csSup_lt (Nat.lt_succ_self (N t)) (hbdd t))
  have hNt : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun m ↦ ?_
    filter_upwards [eventually_ge_atTop (S m)] with t ht
    exact le_csSup (hbdd t) ht
  have hg : Tendsto (fun n : ℕ ↦ S (n + 1) / n) atTop (𝓝 μ) := by
    have h1 : Tendsto (fun n : ℕ ↦ S (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 μ) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
      simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
    have h3 := h1.mul h2
    rw [mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  have htN : Tendsto (fun t ↦ t / N t) atTop (𝓝 μ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim.comp hNt) (hg.comp hNt) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact div_le_div_of_nonneg_right (hmem t ht) (Nat.cast_nonneg _)
    · exact Eventually.of_forall fun t ↦
        div_le_div_of_nonneg_right (hnot t).le (Nat.cast_nonneg _)
  simpa only [inv_div] using htN.inv₀ hμ.ne'

/-- **Proposition (renewal counts).** Let `T_1, T_2, …` be i.i.d. and positive, with the finite
mean `μ`. Let `S_n = T_1 + ⋯ + T_n` and `N_t = max {n ≥ 0 : S_n ≤ t}`, with `S_0 = 0`. Then
`N_t / t → 1 / μ` almost surely, as `t → ∞`.

In Lean: `N_t` is the supremum in `ℕ` of `{n | S_n ≤ t}`. That set is bounded on the event of the
strong law, where the proof works. The rate is `(P[T 0])⁻¹`. -/
@[book "prop:slaw-renewal"]
theorem slaw_renewal [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} (hind : iIndepFun T P)
    (hident : ∀ i, IdentDistrib (T i) (T 0) P P) (hpos : ∀ i ω, 0 < T i ω)
    (hint : Integrable (T 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ (sSup {n : ℕ | ∑ i ∈ Finset.range n, T i ω ≤ t} : ℕ) / t)
      atTop (𝓝 (P[T 0])⁻¹) := by
  have hμ : 0 < P[T 0] := by
    rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (hpos 0 ω).le) hint]
    have hs : Function.support (T 0) = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ (hpos 0 ω).ne'
    simp [hs]
  filter_upwards [slaw_iid_truncation T hint hind hident] with ω hω
  exact slaw_renewal_det (S := fun n ↦ ∑ i ∈ Finset.range n, T i ω) (by simp) hμ hω

/-- The first step of the proof of the Glivenko-Cantelli theorem `slaw_glivenko_cantelli`: for
each real `x`, the fraction `F_n(x)` of `X_1, …, X_n` that are at most `x` tends to
`F(x) = P(X_1 ≤ x)` almost surely. -/
theorem slaw_glivenko_pointwise [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (x : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (((Finset.range n).filter fun i ↦ X i ω ≤ x).card : ℝ) / n)
      atTop (𝓝 (P.real {ω | X 0 ω ≤ x})) := by
  set f : ℝ → ℝ := (Set.Iic x).indicator 1 with hfdef
  have hf : Measurable f := measurable_one.indicator measurableSet_Iic
  have heq : ∀ i, f ∘ X i = (X i ⁻¹' Set.Iic x).indicator 1 := fun i ↦ by
    funext ω
    by_cases h : X i ω ≤ x
    · rw [Set.indicator_of_mem (show ω ∈ X i ⁻¹' Set.Iic x from h)]
      simp [hfdef, h]
    · rw [Set.indicator_of_notMem (show ω ∉ X i ⁻¹' Set.Iic x from h)]
      simp [hfdef, h]
  have hint : Integrable (f ∘ X 0) P := by
    rw [heq 0]
    exact (integrable_const (1 : ℝ)).indicator (hX 0 measurableSet_Iic)
  have h := slaw_iid_truncation (fun i ↦ f ∘ X i) hint (hind.comp (fun _ ↦ f) fun _ ↦ hf)
    fun i ↦ (hident i).comp hf
  have hmean : P[f ∘ X 0] = P.real {ω | X 0 ω ≤ x} := by
    rw [heq 0, integral_indicator_one (hX 0 measurableSet_Iic)]
    rfl
  filter_upwards [h] with ω hω
  have hsum : ∀ n, ∑ i ∈ Finset.range n, (f ∘ X i) ω =
      (((Finset.range n).filter fun i ↦ X i ω ≤ x).card : ℝ) := by
    intro n
    simp [hfdef, Set.indicator_apply, Finset.sum_boole]
  simp only [hsum, hmean] at hω
  exact hω

/-- The fraction `F_n(x-)` of `X_1, …, X_n` that are below `x` tends to `F(x-) = P(X_1 < x)`
almost surely: the strong law for the indicators of `{X_k < x}`. -/
theorem slaw_glivenko_pointwise_lt [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (x : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (((Finset.range n).filter fun i ↦ X i ω < x).card : ℝ) / n)
      atTop (𝓝 (P.real {ω | X 0 ω < x})) := by
  set f : ℝ → ℝ := (Set.Iio x).indicator 1 with hfdef
  have hf : Measurable f := measurable_one.indicator measurableSet_Iio
  have heq : ∀ i, f ∘ X i = (X i ⁻¹' Set.Iio x).indicator 1 := fun i ↦ by
    funext ω
    by_cases h : X i ω < x
    · rw [Set.indicator_of_mem (show ω ∈ X i ⁻¹' Set.Iio x from h)]
      simp [hfdef, h]
    · rw [Set.indicator_of_notMem (show ω ∉ X i ⁻¹' Set.Iio x from h)]
      simp [hfdef, h]
  have hint : Integrable (f ∘ X 0) P := by
    rw [heq 0]
    exact (integrable_const (1 : ℝ)).indicator (hX 0 measurableSet_Iio)
  have h := slaw_iid_truncation (fun i ↦ f ∘ X i) hint (hind.comp (fun _ ↦ f) fun _ ↦ hf)
    fun i ↦ (hident i).comp hf
  have hmean : P[f ∘ X 0] = P.real {ω | X 0 ω < x} := by
    rw [heq 0, integral_indicator_one (hX 0 measurableSet_Iio)]
    rfl
  filter_upwards [h] with ω hω
  have hsum : ∀ n, ∑ i ∈ Finset.range n, (f ∘ X i) ω =
      (((Finset.range n).filter fun i ↦ X i ω < x).card : ℝ) := by
    intro n
    simp [hfdef, Set.indicator_apply, Finset.sum_boole]
  simp only [hsum, hmean] at hω
  exact hω

/-- A quantile: for `0 < c < 1` there is a point `q` with `P(Y < q) ≤ c ≤ P(Y ≤ q)`, and `q` is
at most each `y` with `c ≤ P(Y ≤ y)`. It is `q = inf {y : F(y) ≥ c}` for the distribution
function `F`, Mathlib's `cdf` of the law of `Y`. -/
theorem slaw_quantile [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ q : ℝ, c ≤ P.real {ω | Y ω ≤ q} ∧ P.real {ω | Y ω < q} ≤ c ∧
      ∀ y, c ≤ P.real {ω | Y ω ≤ y} → q ≤ y := by
  have hν : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  set F := cdf (P.map Y) with hFdef
  have hF : ∀ x, P.real {ω | Y ω ≤ x} = F x := fun x ↦ by
    rw [hFdef, cdf_eq_real, map_measureReal_apply hY measurableSet_Iic]
    rfl
  simp only [hF]
  set A := {x | c ≤ F x}
  have hne : A.Nonempty := by
    obtain ⟨x, hx⟩ :=
      ((tendsto_cdf_atTop (μ := P.map Y)).eventually (eventually_gt_nhds hc1)).exists
    exact ⟨x, hx.le⟩
  obtain ⟨a, ha⟩ := eventually_atBot.1
    ((tendsto_cdf_atBot (μ := P.map Y)).eventually (eventually_lt_nhds hc0))
  have hbdd : BddBelow A := ⟨a, fun y hy ↦ by
    by_contra h
    exact absurd (hy : c ≤ F y) (not_le.2 (ha y (not_le.1 h).le))⟩
  have hlow : ∀ y, y < sInf A → F y < c := fun y hy ↦ by
    by_contra h
    exact absurd (csInf_le hbdd (not_lt.1 h : c ≤ F y)) (not_le.2 hy)
  refine ⟨sInf A, ?_, ?_, fun y hy ↦ csInf_le hbdd hy⟩
  · have ht : Tendsto F (𝓝[>] sInf A) (𝓝 (F (sInf A))) :=
      (F.right_continuous _).mono Set.Ioi_subset_Ici_self
    refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
    by_contra h
    have hlb : y ≤ sInf A := le_csInf hne fun b hb ↦ by
      by_contra hby
      exact absurd ((hb : c ≤ F b).trans (F.mono (not_le.1 hby).le)) h
    exact absurd (hy : sInf A < y) (not_lt.2 hlb)
  · have h := (F.measure_Iio (tendsto_cdf_atBot (P.map Y)) (sInf A))
    rw [hFdef, measure_cdf] at h
    have hlim : Function.leftLim F (sInf A) ≤ c :=
      le_of_tendsto (F.mono.tendsto_leftLim _)
        (eventually_nhdsWithin_of_forall fun y hy ↦ (hlow y hy).le)
    have hreal : P.real {ω | Y ω < sInf A} = (P.map Y).real (Set.Iio (sInf A)) := by
      rw [map_measureReal_apply hY measurableSet_Iio]
      rfl
    rw [hreal, measureReal_def, h, ENNReal.toReal_ofReal', sub_zero]
    exact max_le hlim hc0.le

/-- The bracketing step of the Glivenko-Cantelli theorem. Let `F` and `G` be nondecreasing with
values in `[0, 1]`, let `Flt` and `H` be the matching functions for strict inequalities, and let
`q j` be quantiles for the levels `j / m`, `1 ≤ j < m`. If `G` and `H` are within `δ` of `F` and
`Flt` at these points, then `|G(x) - F(x)| ≤ 1 / m + δ` for each `x`. -/
theorem slaw_gc_bracket {F Flt G H : ℝ → ℝ} {m : ℕ} (hm : 2 ≤ m) (q : ℕ → ℝ)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1) (hFm : Monotone F)
    (hq1 : ∀ j, 1 ≤ j → j < m → (j : ℝ) / m ≤ F (q j))
    (hq2 : ∀ j, 1 ≤ j → j < m → Flt (q j) ≤ (j : ℝ) / m)
    (hq3 : ∀ j, 1 ≤ j → j < m → ∀ y, (j : ℝ) / m ≤ F y → q j ≤ y)
    (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1) (hGm : Monotone G)
    (hGH : ∀ y s, y < s → G y ≤ H s) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδG : ∀ j, 1 ≤ j → j < m → |G (q j) - F (q j)| ≤ δ)
    (hδH : ∀ j, 1 ≤ j → j < m → |H (q j) - Flt (q j)| ≤ δ) (x : ℝ) :
    |G x - F x| ≤ 1 / m + δ := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hmF0 : 0 ≤ (m : ℝ) * F x := mul_nonneg hm0.le (hF0 x)
  have hk1 := Nat.floor_le hmF0
  have hk2 := Nat.lt_floor_add_one ((m : ℝ) * F x)
  have hmF1 : (m : ℝ) * F x ≤ m := mul_le_of_le_one_right hm0.le (hF1 x)
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · by_cases hx : (m : ℝ) - 1 ≤ m * F x
    · have h1 : 1 - F x ≤ 1 / m := by
        rw [le_div_iff₀ hm0]
        linarith
      linarith [hG1 x]
    · push Not at hx
      set k := ⌊(m : ℝ) * F x⌋₊
      have hj1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
      have hjm : k + 1 < m := by
        have h : (k : ℝ) + 1 < m := by linarith
        exact_mod_cast h
      have hxq : x < q (k + 1) := by
        by_contra hc
        have h1 := hq1 (k + 1) hj1 hjm
        rw [div_le_iff₀ hm0] at h1
        push_cast at h1
        have h2 := mul_le_mul_of_nonneg_right (hFm (not_lt.1 hc)) hm0.le
        linarith
      have h2 := hq2 (k + 1) hj1 hjm
      have h3 := (abs_le.1 (hδH (k + 1) hj1 hjm)).2
      have h4 : ((k + 1 : ℕ) : ℝ) / m ≤ F x + 1 / m := by
        rw [div_le_iff₀ hm0, add_mul, one_div_mul_cancel hm0.ne']
        push_cast
        linarith
      linarith [hGH x _ hxq]
  · by_cases hx : (m : ℝ) * F x < 1
    · have h1 : F x ≤ 1 / m := by
        rw [le_div_iff₀ hm0]
        linarith
      linarith [hG0 x]
    · push Not at hx
      obtain ⟨j, hj1, hjm, hjF, hFj⟩ : ∃ j : ℕ, 1 ≤ j ∧ j < m ∧ (j : ℝ) ≤ m * F x ∧
          (m : ℝ) * F x ≤ j + 1 := by
        by_cases hkm : ⌊(m : ℝ) * F x⌋₊ < m
        · exact ⟨_, (Nat.one_le_floor_iff _).2 hx, hkm, hk1, hk2.le⟩
        · refine ⟨m - 1, by omega, by omega, ?_, ?_⟩
          · have hmk : (m : ℝ) ≤ ⌊(m : ℝ) * F x⌋₊ := by exact_mod_cast not_lt.1 hkm
            rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
            linarith
          · rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
            linarith
      have hqx : q j ≤ x := hq3 j hj1 hjm x ((div_le_iff₀ hm0).2 (by linarith))
      have h1 := hq1 j hj1 hjm
      rw [div_le_iff₀ hm0] at h1
      have h3 := (abs_le.1 (hδG j hj1 hjm)).1
      have h4 : F x - F (q j) ≤ 1 / m := by
        rw [le_div_iff₀ hm0]
        linarith
      linarith [hGm hqx]

/-- **Proposition (Glivenko-Cantelli).** Let `X_1, X_2, …` be i.i.d. with the distribution
function `F`. Then `D_n = sup_x |F_n(x) - F(x)| → 0` almost surely.

In Lean: `F_n(x)` is the fraction of `X_1, …, X_n` that are at most `x`, and
`F(x) = P(X_1 ≤ x)`. The supremum `D_n` is the supremum in `ℝ` over all real `x`; the set of the
values is bounded, since both functions take values in `[0, 1]`. -/
@[book "prop:slaw-glivenko-cantelli"]
theorem slaw_glivenko_cantelli [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ⨆ x : ℝ,
      |(((Finset.range n).filter fun i ↦ X i ω ≤ x).card : ℝ) / n - P.real {ω | X 0 ω ≤ x}|)
      atTop (𝓝 0) := by
  have hq : ∀ c : ℝ, ∃ q : ℝ, 0 < c → c < 1 → c ≤ P.real {ω | X 0 ω ≤ q} ∧
      P.real {ω | X 0 ω < q} ≤ c ∧ ∀ y, c ≤ P.real {ω | X 0 ω ≤ y} → q ≤ y := by
    intro c
    by_cases h : 0 < c ∧ c < 1
    · obtain ⟨q, hq⟩ := slaw_quantile (P := P) (hX 0) h.1 h.2
      exact ⟨q, fun _ _ ↦ hq⟩
    · exact ⟨0, fun h0 h1 ↦ absurd ⟨h0, h1⟩ h⟩
  choose q hq using hq
  have hae : ∀ᵐ ω ∂P, ∀ m j : ℕ,
      Tendsto (fun n : ℕ ↦ (((Finset.range n).filter fun i ↦ X i ω ≤ q ((j : ℝ) / m)).card : ℝ) / n)
        atTop (𝓝 (P.real {ω | X 0 ω ≤ q ((j : ℝ) / m)})) ∧
      Tendsto (fun n : ℕ ↦ (((Finset.range n).filter fun i ↦ X i ω < q ((j : ℝ) / m)).card : ℝ) / n)
        atTop (𝓝 (P.real {ω | X 0 ω < q ((j : ℝ) / m)})) := by
    rw [ae_all_iff]
    intro m
    rw [ae_all_iff]
    intro j
    filter_upwards [slaw_glivenko_pointwise hX hind hident (q ((j : ℝ) / m)),
      slaw_glivenko_pointwise_lt hX hind hident (q ((j : ℝ) / m))] with ω h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hae] with ω hω
  set G : ℕ → ℝ → ℝ := fun n x ↦
    (((Finset.range n).filter fun i ↦ X i ω ≤ x).card : ℝ) / n
  set H : ℕ → ℝ → ℝ := fun n x ↦
    (((Finset.range n).filter fun i ↦ X i ω < x).card : ℝ) / n
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    ha.trans_le (Real.iSup_nonneg fun x ↦ abs_nonneg _), fun b hb ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / b + 1)
  have h2b : 0 < 2 / b := by positivity
  have hm0 : (0 : ℝ) < m := by linarith
  have hm2 : 2 ≤ m := by
    have h : (1 : ℝ) < m := by linarith
    have h' : 1 < m := by exact_mod_cast h
    omega
  have hmb : 1 / (m : ℝ) + 1 / m < b := by
    have h : 2 / b < m - 1 := by linarith
    rw [div_lt_iff₀ hb] at h
    rw [← add_div, div_lt_iff₀ hm0]
    linarith
  have hev : ∀ᶠ n in atTop, ∀ j ∈ Finset.range m,
      |G n (q ((j : ℝ) / m)) - P.real {ω | X 0 ω ≤ q ((j : ℝ) / m)}| < 1 / m ∧
      |H n (q ((j : ℝ) / m)) - P.real {ω | X 0 ω < q ((j : ℝ) / m)}| < 1 / m := by
    refine (eventually_all_finset _).2 fun j _ ↦ ?_
    have hε : (0 : ℝ) < 1 / m := by positivity
    filter_upwards [Metric.tendsto_nhds.1 (hω m j).1 _ hε, Metric.tendsto_nhds.1 (hω m j).2 _ hε]
      with n h1 h2
    rw [Real.dist_eq] at h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hev] with n hn
  refine lt_of_le_of_lt (ciSup_le fun x ↦ ?_) hmb
  refine slaw_gc_bracket (F := fun x ↦ P.real {ω | X 0 ω ≤ x})
    (Flt := fun x ↦ P.real {ω | X 0 ω < x}) (G := G n) (H := H n) (δ := 1 / m) hm2
    (fun j ↦ q ((j : ℝ) / m)) (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)
    (fun x y hxy ↦ measureReal_mono fun ω (hω : X 0 ω ≤ x) ↦ hω.trans hxy) ?_ ?_ ?_
    (fun x ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ ?_ ?_ (by positivity)
    (fun j _ hjm ↦ (hn j (Finset.mem_range.2 hjm)).1.le)
    (fun j _ hjm ↦ (hn j (Finset.mem_range.2 hjm)).2.le) x
  · intro j hj1 hjm
    exact (hq _ (div_pos (Nat.cast_pos.2 (by omega)) hm0)
      ((div_lt_one hm0).2 (by exact_mod_cast hjm))).1
  · intro j hj1 hjm
    exact (hq _ (div_pos (Nat.cast_pos.2 (by omega)) hm0)
      ((div_lt_one hm0).2 (by exact_mod_cast hjm))).2.1
  · intro j hj1 hjm
    exact (hq _ (div_pos (Nat.cast_pos.2 (by omega)) hm0)
      ((div_lt_one hm0).2 (by exact_mod_cast hjm))).2.2
  · intro x
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
  · intro x y hxy
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine Nat.cast_le.2 (Finset.card_le_card fun i hi ↦ ?_)
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans hxy⟩
  · intro y s hys
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine Nat.cast_le.2 (Finset.card_le_card fun i hi ↦ ?_)
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans_lt hys⟩

/-- A variable measurable for the natural filtration of an independent sequence at the time `n`
is independent of each function of the next variable `X (n + 1)`. -/
theorem slaw_indepFun_natural {X : ℕ → Ω → ℝ} (hXs : ∀ i, StronglyMeasurable (X i))
    (hind : iIndepFun X P) {n : ℕ} {Z W : Ω → ℝ}
    (hZ : Measurable[Filtration.natural X hXs n] Z)
    (hW : Measurable[MeasurableSpace.comap (X (n + 1)) inferInstance] W) : IndepFun Z W P := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left
    (hind.indep_comap_natural_of_lt hXs (Nat.lt_succ_self n)).symm hZ.comap_le) hW.comap_le

/-- **Lemma (the maximal inequality from below).** Let `X_1, …, X_n` be independent with the mean
`0`, `|X_k| ≤ c` for all `k` and `Var(S_n) > 0`. Then for each `λ > 0`,
`P(max_{k ≤ n} |S_k| ≤ λ) ≤ (λ + c)² / Var(S_n)`.

In Lean: the variables are `X 0, …, X n`, with `S_k = X 0 + ⋯ + X k`, and the event is
`|S_k| ≤ λ` for all `k ≤ n`. The proof follows the book, with the stopped sum
`Y_n = ∑_{k ≤ n} X_k 1{|S_j| ≤ λ for all j < k}`. -/
@[book "lem:slaw-lower-maximal"]
theorem slaw_lower_maximal [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hmean : ∀ i, P[X i] = 0) {c : ℝ} (hc : ∀ i ω, |X i ω| ≤ c) (n : ℕ)
    (hvar : 0 < variance (fun ω ↦ ∑ i ∈ Finset.range (n + 1), X i ω) P) {l : ℝ} (hl : 0 < l) :
    P.real {ω | ∀ k ≤ n, |∑ i ∈ Finset.range (k + 1), X i ω| ≤ l} ≤
      (l + c) ^ 2 / variance (fun ω ↦ ∑ i ∈ Finset.range (n + 1), X i ω) P := by
  have hXs : ∀ i, StronglyMeasurable (X i) := fun i ↦ (hX i).stronglyMeasurable
  set F := Filtration.natural X hXs
  have hXF : ∀ j i, j ≤ i → Measurable[F i] (X j) := fun j i h ↦
    ((Filtration.stronglyAdapted_natural hXs j).mono (F.mono h)).measurable
  have hL2 : ∀ i, MemLp (X i) 2 P := fun i ↦
    MemLp.of_bound (hX i).aestronglyMeasurable c (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hc i ω)
  set S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range (k + 1), X i ω with hS
  set A : ℕ → Set Ω := fun k ↦ ⋂ j ∈ Finset.range k, {ω | |S j ω| ≤ l} with hA
  have hSF : ∀ k i, k ≤ i → Measurable[F i] (S k) := fun k i h ↦
    Finset.measurable_fun_sum _ fun j hj ↦ hXF j i (by rw [Finset.mem_range] at hj; omega)
  have hAF : ∀ k i, k ≤ i + 1 → MeasurableSet[F i] (A k) := fun k i h ↦
    Finset.measurableSet_biInter _ fun j hj ↦ measurableSet_le
      (continuous_abs.measurable.comp (hSF j i (by rw [Finset.mem_range] at hj; omega)))
      measurable_const
  have hAm : ∀ k, MeasurableSet (A k) := fun k ↦ F.le k _ (hAF k k (by omega))
  have hmemA : ∀ k ω, ω ∈ A k ↔ ∀ j < k, |S j ω| ≤ l := fun k ω ↦ by
    simp [hA]
  set Y : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range (k + 1), (A j).indicator (X j) ω with hY
  have hYsucc : ∀ k ω, Y (k + 1) ω = Y k ω + (A (k + 1)).indicator (X (k + 1)) ω :=
    fun k ω ↦ Finset.sum_range_succ _ _
  have hYF : ∀ k, Measurable[F k] (Y k) := fun k ↦
    Finset.measurable_fun_sum _ fun j hj ↦
      (hXF j k (by rw [Finset.mem_range] at hj; omega)).indicator
        (hAF j k (by rw [Finset.mem_range] at hj; omega))
  have hbound : ∀ k ω, (ω ∈ A (k + 1) → Y k ω = S k ω) ∧ |Y k ω| ≤ l + c := by
    intro k
    induction k with
    | zero =>
      intro ω
      have h0 : Y 0 ω = X 0 ω := by simp [hY, hA]
      refine ⟨fun _ ↦ by rw [h0]; simp [hS], ?_⟩
      rw [h0]
      linarith [hc 0 ω]
    | succ k ih =>
      intro ω
      obtain ⟨ih1, ih2⟩ := ih ω
      have hSs : S (k + 1) ω = S k ω + X (k + 1) ω := Finset.sum_range_succ _ _
      by_cases hk : ω ∈ A (k + 1)
      · have hYe : Y (k + 1) ω = S (k + 1) ω := by
          rw [hYsucc, Set.indicator_of_mem hk, ih1 hk, hSs]
        refine ⟨fun _ ↦ hYe, ?_⟩
        rw [hYe, hSs]
        have h1 : |S k ω| ≤ l := (hmemA _ _).1 hk k (Nat.lt_succ_self k)
        calc |S k ω + X (k + 1) ω| ≤ |S k ω| + |X (k + 1) ω| := abs_add_le _ _
          _ ≤ l + c := add_le_add h1 (hc _ _)
      · have hYe : Y (k + 1) ω = Y k ω := by
          rw [hYsucc, Set.indicator_of_notMem hk, add_zero]
        refine ⟨fun h ↦ absurd ((hmemA _ _).2 fun j hj ↦ (hmemA _ _).1 h j (by omega)) hk, ?_⟩
        rw [hYe]
        exact ih2
  have hYint : ∀ k, MemLp (Y k) 2 P := fun k ↦ MemLp.of_bound
    ((hYF k).mono (F.le k) le_rfl).aestronglyMeasurable (l + c)
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact (hbound k ω).2)
  have hmom : ∀ k, ∫ ω, Y k ω ^ 2 ∂P =
      ∑ j ∈ Finset.range (k + 1), P.real (A j) * ∫ ω, X j ω ^ 2 ∂P := by
    intro k
    induction k with
    | zero => simp [hY, hA]
    | succ k ih =>
      have hAk := hAF (k + 1) k le_rfl
      have hind1 : IndepFun ((A (k + 1)).indicator (Y k)) (X (k + 1)) P :=
        slaw_indepFun_natural hXs hind ((hYF k).indicator hAk) (comap_measurable _)
      have hind2 : IndepFun ((A (k + 1)).indicator fun _ ↦ (1 : ℝ))
          (fun ω ↦ X (k + 1) ω ^ 2) P :=
        slaw_indepFun_natural hXs hind (measurable_const.indicator hAk)
          ((comap_measurable _).pow_const 2)
      have hi1 : Integrable (fun ω ↦ (A (k + 1)).indicator (Y k) ω * X (k + 1) ω) P :=
        ((hYint k).indicator (hAm (k + 1)).nullMeasurableSet).integrable_mul (hL2 _)
      have hi2 : Integrable
          (fun ω ↦ (A (k + 1)).indicator (fun _ ↦ (1 : ℝ)) ω * X (k + 1) ω ^ 2) P :=
        ((hL2 (k + 1)).integrable_sq.indicator (hAm (k + 1))).congr
          (Eventually.of_forall fun ω ↦ by by_cases h : ω ∈ A (k + 1) <;> simp [h])
      have hcross : ∫ ω, (A (k + 1)).indicator (Y k) ω * X (k + 1) ω ∂P = 0 := by
        rw [hind1.integral_fun_mul_eq_mul_integral
          ((hYint k).indicator (hAm (k + 1)).nullMeasurableSet).aestronglyMeasurable
          (hX _).aestronglyMeasurable,
          hmean, mul_zero]
      have hsq : ∫ ω, (A (k + 1)).indicator (fun _ ↦ (1 : ℝ)) ω * X (k + 1) ω ^ 2 ∂P =
          P.real (A (k + 1)) * ∫ ω, X (k + 1) ω ^ 2 ∂P := by
        rw [hind2.integral_fun_mul_eq_mul_integral
          (aestronglyMeasurable_const.indicator (hAm (k + 1)))
          ((hX _).pow_const 2).aestronglyMeasurable,
          integral_indicator_const _ (hAm (k + 1)), smul_eq_mul, mul_one]
      have hexp : ∀ ω, Y (k + 1) ω ^ 2 = Y k ω ^ 2 +
          2 * ((A (k + 1)).indicator (Y k) ω * X (k + 1) ω) +
          (A (k + 1)).indicator (fun _ ↦ (1 : ℝ)) ω * X (k + 1) ω ^ 2 := by
        intro ω
        rw [hYsucc]
        by_cases h : ω ∈ A (k + 1)
        · simp only [Set.indicator_of_mem h]
          ring
        · simp only [Set.indicator_of_notMem h]
          ring
      rw [integral_congr_ae (Eventually.of_forall hexp),
        integral_add (f := fun ω ↦ Y k ω ^ 2 + 2 * ((A (k + 1)).indicator (Y k) ω * X (k + 1) ω))
          ((hYint k).integrable_sq.add (hi1.const_mul 2)) hi2,
        integral_add (f := fun ω ↦ Y k ω ^ 2)
          (g := fun ω ↦ 2 * ((A (k + 1)).indicator (Y k) ω * X (k + 1) ω))
          (hYint k).integrable_sq (hi1.const_mul 2), integral_const_mul, hcross,
        hsq, ih, Finset.sum_range_succ _ (k + 1)]
      ring
  have hvsum : variance (fun ω ↦ ∑ i ∈ Finset.range (n + 1), X i ω) P =
      ∑ j ∈ Finset.range (n + 1), ∫ ω, X j ω ^ 2 ∂P := by
    rw [(slaw_maximal hX hL2 hind hmean n one_pos).2]
    exact Finset.sum_congr rfl fun j _ ↦
      variance_of_integral_eq_zero (hX j).aemeasurable (hmean j)
  have hset : {ω | ∀ k ≤ n, |∑ i ∈ Finset.range (k + 1), X i ω| ≤ l} = A (n + 1) := by
    ext ω
    rw [hmemA]
    exact ⟨fun h j hj ↦ h j (by omega), fun h k hk ↦ h k (by omega)⟩
  rw [le_div_iff₀ hvar, hvsum, hset, Finset.mul_sum]
  calc ∑ j ∈ Finset.range (n + 1), P.real (A (n + 1)) * ∫ ω, X j ω ^ 2 ∂P
      ≤ ∑ j ∈ Finset.range (n + 1), P.real (A j) * ∫ ω, X j ω ^ 2 ∂P := by
        refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
          (measureReal_mono fun ω h ↦ (hmemA _ _).2 fun i hi ↦ (hmemA _ _).1 h i ?_)
          (integral_nonneg fun ω ↦ sq_nonneg _)
        rw [Finset.mem_range] at hj
        omega
    _ = ∫ ω, Y n ω ^ 2 ∂P := (hmom n).symm
    _ ≤ ∫ _, (l + c) ^ 2 ∂P := integral_mono (hYint n).integrable_sq (integrable_const _)
        fun ω ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbound n ω).2 2
    _ = (l + c) ^ 2 := by simp

/-- A sum of independent symmetric variables is symmetric. -/
theorem slaw_identDistrib_neg_sum [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hsym : ∀ i, IdentDistrib (X i) (fun ω ↦ -X i ω) P P) (s : Finset ℕ) :
    IdentDistrib (∑ i ∈ s, X i) (∑ i ∈ s, fun ω ↦ -X i ω) P P := by
  have hXn : ∀ i, Measurable fun ω ↦ -X i ω := fun i ↦ (hX i).neg
  have hnind : iIndepFun (fun i ω ↦ -X i ω) P :=
    hind.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IdentDistrib.refl measurable_zero.aemeasurable
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hm : Measurable (∑ i ∈ s, X i) := by
      convert Finset.measurable_sum s (fun i _ ↦ hX i) using 1
      ext ω
      simp
    have hmn : Measurable (∑ i ∈ s, fun ω ↦ -X i ω) := by
      convert Finset.measurable_sum s (fun i _ ↦ hXn i) using 1
      ext ω
      simp
    refine ⟨((hX j).add hm).aemeasurable, ((hXn j).add hmn).aemeasurable, ?_⟩
    rw [add_comm (X j), add_comm (fun ω ↦ -X j ω),
      (hind.indepFun_finsetSum_of_notMem hX hj).map_add_eq_map_conv_map hm (hX j),
      (hnind.indepFun_finsetSum_of_notMem hXn hj).map_add_eq_map_conv_map hmn (hXn j),
      ih.map_eq, (hsym j).map_eq]

/-- A symmetric variable is `≥ 0` with probability at least `1 / 2`, and `≤ 0` as well. -/
theorem slaw_sym_half [IsProbabilityMeasure P] {T : Ω → ℝ}
    (hsym : IdentDistrib T (fun ω ↦ -T ω) P P) :
    1 ≤ 2 * P {ω | 0 ≤ T ω} ∧ 1 ≤ 2 * P {ω | T ω ≤ 0} := by
  have heq : P {ω | 0 ≤ T ω} = P {ω | T ω ≤ 0} := by
    have h := hsym.measure_mem_eq (measurableSet_Ici (a := (0 : ℝ)))
    simpa [Set.preimage, neg_nonneg] using h
  have h1 : (1 : ℝ≥0∞) ≤ P {ω | 0 ≤ T ω} + P {ω | T ω ≤ 0} := by
    rw [← measure_univ (μ := P)]
    refine (measure_mono fun ω _ ↦ ?_).trans (measure_union_le _ _)
    rcases le_total 0 (T ω) with h | h
    · exact Or.inl h
    · exact Or.inr h
  rw [heq] at h1
  rw [heq, two_mul]
  exact ⟨h1, h1⟩

/-- If `C` and `D` come from independent `σ`-algebras and `P(D) ≥ 1 / 2`, then
`P(C) ≤ 2 P(C ∩ D)`. -/
theorem slaw_levy_half {M1 M2 : MeasurableSpace Ω} (hind : Indep M1 M2 P) {C D : Set Ω}
    (hC : MeasurableSet[M1] C) (hD : MeasurableSet[M2] D) (hhalf : 1 ≤ 2 * P D) :
    P C ≤ 2 * P (C ∩ D) := by
  rw [(Indep_iff M1 M2 P).1 hind C D hC hD]
  calc P C = P C * 1 := (mul_one _).symm
    _ ≤ P C * (2 * P D) := by gcongr
    _ = 2 * (P C * P D) := by ring

/-- The counting step of Lévy's inequality: disjoint events `B_k`, each at most twice as likely
as a part `G_k` of it that lies in `E`. -/
theorem slaw_levy_aux {B G : ℕ → Set Ω} {E : Set Ω} (n : ℕ) (hBm : ∀ k, MeasurableSet (B k))
    (hGm : ∀ k, MeasurableSet (G k)) (hGB : ∀ k, G k ⊆ B k)
    (hdisj : ∀ j k, j < k → Disjoint (B j) (B k)) (hGE : ∀ k ≤ n, G k ⊆ E)
    (hBG : ∀ k ≤ n, P (B k) ≤ 2 * P (G k)) :
    P (⋃ k ∈ Finset.range (n + 1), B k) ≤ 2 * P E := by
  have hpd : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint B := by
    intro j _ k _ hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact hdisj j k h
    · exact (hdisj k j h).symm
  have hpdG : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint G := hpd.mono fun k ↦ hGB k
  rw [measure_biUnion_finset hpd fun k _ ↦ hBm k]
  calc ∑ k ∈ Finset.range (n + 1), P (B k) ≤ ∑ k ∈ Finset.range (n + 1), 2 * P (G k) :=
        Finset.sum_le_sum fun k hk ↦ hBG k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    _ = 2 * P (⋃ k ∈ Finset.range (n + 1), G k) := by
        rw [← Finset.mul_sum, measure_biUnion_finset hpdG fun k _ ↦ hGm k]
    _ ≤ 2 * P E := by
        gcongr
        exact Set.iUnion₂_subset fun k hk ↦ hGE k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))

/-- **Proposition (Lévy's inequality).** Let `X_1, …, X_n` be independent and symmetric. Then
for each real `λ`, `P(max_{k ≤ n} S_k ≥ λ) ≤ 2 P(S_n ≥ λ)` and
`P(max_{k ≤ n} |S_k| ≥ λ) ≤ 2 P(|S_n| ≥ λ)`.

In Lean: the variables are `X 0, …, X n`, with `S_k = X 0 + ⋯ + X k`. Symmetric means that `X_k`
and `-X_k` have one law. The event `max_{k ≤ n} S_k ≥ λ` is written as `S_k ≥ λ` for some
`k ≤ n`. -/
@[book "prop:slaw-levy-inequality"]
theorem slaw_levy_inequality [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hsym : ∀ i, IdentDistrib (X i) (fun ω ↦ -X i ω) P P) (n : ℕ) (l : ℝ) :
    P {ω | ∃ k ≤ n, l ≤ ∑ i ∈ Finset.range (k + 1), X i ω} ≤
      2 * P {ω | l ≤ ∑ i ∈ Finset.range (n + 1), X i ω} ∧
    P {ω | ∃ k ≤ n, l ≤ |∑ i ∈ Finset.range (k + 1), X i ω|} ≤
      2 * P {ω | l ≤ |∑ i ∈ Finset.range (n + 1), X i ω|} := by
  classical
  set S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range (k + 1), X i ω
  set T : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.Ico (k + 1) (n + 1), X i ω with hTdef
  set M1 : ℕ → MeasurableSpace Ω :=
    fun k ↦ ⨆ i ∈ {i | i ≤ k}, MeasurableSpace.comap (X i) inferInstance
  set M2 : ℕ → MeasurableSpace Ω :=
    fun k ↦ ⨆ i ∈ {i | k < i}, MeasurableSpace.comap (X i) inferInstance
  have hI : ∀ k, Indep (M1 k) (M2 k) P := fun k ↦
    indep_iSup_of_disjoint (fun i ↦ (hX i).comap_le) hind
      (Set.disjoint_left.2 fun i (h1 : i ≤ k) (h2 : k < i) ↦ by omega)
  have hS1 : ∀ k j, j ≤ k → Measurable[M1 k] (S j) := fun k j hj ↦
    Finset.measurable_fun_sum _ fun i hi ↦ measurable_iff_comap_le.2
      (le_iSup₂ (f := fun i (_ : i ∈ {i | i ≤ k}) ↦ MeasurableSpace.comap (X i) inferInstance) i
        (show i ≤ k by rw [Finset.mem_range] at hi; omega))
  have hT2 : ∀ k, Measurable[M2 k] (T k) := fun k ↦
    Finset.measurable_fun_sum _ fun i hi ↦ measurable_iff_comap_le.2
      (le_iSup₂ (f := fun i (_ : i ∈ {i | k < i}) ↦ MeasurableSpace.comap (X i) inferInstance) i
        (show k < i by rw [Finset.mem_Ico] at hi; omega))
  have hM1le : ∀ k, M1 k ≤ ‹MeasurableSpace Ω› := fun k ↦ iSup₂_le fun i _ ↦ (hX i).comap_le
  have hM2le : ∀ k, M2 k ≤ ‹MeasurableSpace Ω› := fun k ↦ iSup₂_le fun i _ ↦ (hX i).comap_le
  have hsplit : ∀ k ≤ n, ∀ ω, S n ω = S k ω + T k ω := fun k hk ω ↦
    (Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ n + 1)).symm
  have hhalf : ∀ k, 1 ≤ 2 * P {ω | 0 ≤ T k ω} ∧ 1 ≤ 2 * P {ω | T k ω ≤ 0} := by
    intro k
    refine slaw_sym_half ?_
    have h := slaw_identDistrib_neg_sum hX hind hsym (Finset.Ico (k + 1) (n + 1))
    have e1 : T k = ∑ i ∈ Finset.Ico (k + 1) (n + 1), X i :=
      funext fun ω ↦ (Finset.sum_apply ω _ X).symm
    have e2 : (fun ω ↦ -T k ω) = ∑ i ∈ Finset.Ico (k + 1) (n + 1), fun ω ↦ -X i ω :=
      funext fun ω ↦ by
        rw [Finset.sum_apply]
        simp [hTdef, Finset.sum_neg_distrib]
    rw [e2, e1]
    exact h
  have hT0 : ∀ k, MeasurableSet[M2 k] {ω | 0 ≤ T k ω} := fun k ↦
    measurableSet_le measurable_const (hT2 k)
  have hT0' : ∀ k, MeasurableSet[M2 k] {ω | T k ω ≤ 0} := fun k ↦
    measurableSet_le (hT2 k) measurable_const
  refine ⟨?_, ?_⟩
  · set B : ℕ → Set Ω := fun k ↦ {ω | l ≤ S k ω} ∩ ⋂ j ∈ Finset.range k, {ω | S j ω < l}
      with hB
    have hB1 : ∀ k, MeasurableSet[M1 k] (B k) := fun k ↦
      (measurableSet_le measurable_const (hS1 k k le_rfl)).inter
        (Finset.measurableSet_biInter _ fun j hj ↦ measurableSet_lt
          (hS1 k j (by rw [Finset.mem_range] at hj; omega)) measurable_const)
    have hcover : {ω | ∃ k ≤ n, l ≤ S k ω} = ⋃ k ∈ Finset.range (n + 1), B k := by
      ext ω
      simp only [hB, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Finset.mem_range, exists_prop]
      constructor
      · rintro ⟨k, hk, hlk⟩
        have hp : ∃ k, l ≤ S k ω := ⟨k, hlk⟩
        exact ⟨Nat.find hp, by have := Nat.find_min' hp hlk; omega, Nat.find_spec hp,
          fun j hj ↦ not_le.1 (Nat.find_min hp hj)⟩
      · rintro ⟨k, hk, hlk, -⟩
        exact ⟨k, by omega, hlk⟩
    rw [hcover]
    refine slaw_levy_aux (G := fun k ↦ B k ∩ {ω | 0 ≤ T k ω}) n (fun k ↦ hM1le k _ (hB1 k))
      (fun k ↦ (hM1le k _ (hB1 k)).inter (hM2le k _ (hT0 k))) (fun k ↦ Set.inter_subset_left)
      (fun j k hjk ↦ Set.disjoint_left.2 fun ω hj hk ↦ ?_) (fun k hk ω hω ↦ ?_)
      fun k _ ↦ slaw_levy_half (hI k) (hB1 k) (hT0 k) (hhalf k).1
    · simp only [hB, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Finset.mem_range] at hj hk
      exact absurd hj.1 (not_le.2 (hk.2 j hjk))
    · simp only [hB, Set.mem_inter_iff, Set.mem_ofPred_eq] at hω
      change l ≤ S n ω
      rw [hsplit k hk ω]
      linarith [hω.1.1, hω.2]
  · set B : ℕ → Set Ω := fun k ↦ {ω | l ≤ |S k ω|} ∩ ⋂ j ∈ Finset.range k, {ω | |S j ω| < l}
      with hB
    have hB1 : ∀ k, MeasurableSet[M1 k] (B k) := fun k ↦
      (measurableSet_le measurable_const (continuous_abs.measurable.comp (hS1 k k le_rfl))).inter
        (Finset.measurableSet_biInter _ fun j hj ↦ measurableSet_lt
          (continuous_abs.measurable.comp (hS1 k j (by rw [Finset.mem_range] at hj; omega)))
          measurable_const)
    have hpos : ∀ k, MeasurableSet[M1 k] {ω | 0 ≤ S k ω} := fun k ↦
      measurableSet_le measurable_const (hS1 k k le_rfl)
    have hcover : {ω | ∃ k ≤ n, l ≤ |S k ω|} = ⋃ k ∈ Finset.range (n + 1), B k := by
      ext ω
      simp only [hB, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Finset.mem_range, exists_prop]
      constructor
      · rintro ⟨k, hk, hlk⟩
        have hp : ∃ k, l ≤ |S k ω| := ⟨k, hlk⟩
        exact ⟨Nat.find hp, by have := Nat.find_min' hp hlk; omega, Nat.find_spec hp,
          fun j hj ↦ not_le.1 (Nat.find_min hp hj)⟩
      · rintro ⟨k, hk, hlk, -⟩
        exact ⟨k, by omega, hlk⟩
    rw [hcover]
    refine slaw_levy_aux (G := fun k ↦ (B k ∩ {ω | 0 ≤ S k ω}) ∩ {ω | 0 ≤ T k ω} ∪
        (B k \ {ω | 0 ≤ S k ω}) ∩ {ω | T k ω ≤ 0}) n (fun k ↦ hM1le k _ (hB1 k))
      (fun k ↦ (((hM1le k _ (hB1 k)).inter (hM1le k _ (hpos k))).inter
        (hM2le k _ (hT0 k))).union
        (((hM1le k _ (hB1 k)).diff (hM1le k _ (hpos k))).inter (hM2le k _ (hT0' k))))
      (fun k ω hω ↦ ?_) (fun j k hjk ↦ Set.disjoint_left.2 fun ω hj hk ↦ ?_)
      (fun k hk ω hω ↦ ?_) fun k _ ↦ ?_
    · rcases hω with h | h
      · exact h.1.1
      · exact h.1.1
    · simp only [hB, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Finset.mem_range] at hj hk
      exact absurd hj.1 (not_le.2 (hk.2 j hjk))
    · change l ≤ |S n ω|
      rw [hsplit k hk ω]
      simp only [hB, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq] at hω
      rcases hω with ⟨⟨⟨h1, -⟩, h2⟩, h3⟩ | ⟨⟨⟨h1, -⟩, h2⟩, h3⟩
      · rw [abs_of_nonneg h2] at h1
        rw [abs_of_nonneg (by linarith)]
        linarith
      · push Not at h2
        rw [abs_of_neg h2] at h1
        rw [abs_of_neg (by linarith)]
        linarith
    · have hA := hM1le k _ (hB1 k)
      have hP := hM1le k _ (hpos k)
      rw [← measure_inter_add_sdiff (B k) hP,
        measure_union (Set.disjoint_left.2 fun ω
          (h1 : ω ∈ (B k ∩ {ω | 0 ≤ S k ω}) ∩ {ω | 0 ≤ T k ω})
          (h2 : ω ∈ (B k \ {ω | 0 ≤ S k ω}) ∩ {ω | T k ω ≤ 0}) ↦ h2.1.2 h1.1.2)
          ((hA.diff hP).inter (hM2le k _ (hT0' k))), mul_add]
      exact add_le_add
        (slaw_levy_half (hI k) ((hB1 k).inter (hpos k)) (hT0 k) (hhalf k).1)
        (slaw_levy_half (hI k) ((hB1 k).diff (hpos k)) (hT0' k) (hhalf k).2)

/-- The divergence half of `slaw_rademacher`. If the series converges on an event of positive
probability, then `a_n → 0`, and the partial sums stay in a band on an event of positive
probability. This contradicts `slaw_lower_maximal`, since the variance `∑_{k ≤ n} a_k²` tends to
`∞`. -/
theorem slaw_rademacher_div [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} (hε : ∀ n, Measurable (ε n))
    (hind : iIndepFun ε P) (hsign : ∀ n ω, ε n ω = 1 ∨ ε n ω = -1)
    (hfair : ∀ n, P {ω | ε n ω = 1} = 1 / 2) {a : ℕ → ℝ} (ha : ¬ Summable fun n ↦ a n ^ 2) :
    ∀ᵐ ω ∂P, ¬ ∃ S, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ε k ω * a k) atTop (𝓝 S) := by
  have hmean0 : ∀ n, P[ε n] = 0 := by
    intro n
    have hs : MeasurableSet {ω | ε n ω = 1} := hε n (measurableSet_singleton 1)
    have h1 : ∀ ω, ε n ω = 2 * {ω | ε n ω = 1}.indicator (1 : Ω → ℝ) ω - 1 := by
      intro ω
      rcases hsign n ω with h | h
      · rw [Set.indicator_of_mem (show ω ∈ {ω | ε n ω = 1} from h)]
        norm_num [h]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | ε n ω = 1} by
          simp only [Set.mem_ofPred_eq, h]; norm_num)]
        norm_num [h]
    rw [integral_congr_ae (Eventually.of_forall h1),
      integral_sub (f := fun ω ↦ 2 * {ω | ε n ω = 1}.indicator (1 : Ω → ℝ) ω)
        (g := fun _ ↦ (1 : ℝ)) (((integrable_const (1 : ℝ)).indicator hs).const_mul 2)
        (integrable_const 1),
      integral_const_mul, integral_indicator_one hs]
    simp [measureReal_def, hfair n]
  set Y : ℕ → Ω → ℝ := fun k ω ↦ ε k ω * a k with hY
  have hYm : ∀ k, Measurable (Y k) := fun k ↦ (hε k).mul_const _
  have hYind : iIndepFun Y P := hind.comp (fun k x ↦ x * a k) fun k ↦ measurable_id.mul_const _
  have hYmean : ∀ k, P[Y k] = 0 := fun k ↦ by
    simp only [hY]
    rw [integral_mul_const, hmean0, zero_mul]
  have hYabs : ∀ k ω, |Y k ω| = |a k| := fun k ω ↦ by
    rcases hsign k ω with h | h <;> simp [hY, h]
  have hYL2 : ∀ k, MemLp (Y k) 2 P := fun k ↦ MemLp.of_bound (hYm k).aestronglyMeasurable |a k|
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, hYabs])
  have hYvar : ∀ k, variance (Y k) P = a k ^ 2 := fun k ↦ by
    have hsq : ∀ ω, Y k ω ^ 2 = a k ^ 2 := fun ω ↦ by rw [← sq_abs, hYabs, sq_abs]
    rw [variance_of_integral_eq_zero (hYm k).aemeasurable (hYmean k)]
    simp [hsq]
  have hV : ∀ n, variance (fun ω ↦ ∑ i ∈ Finset.range (n + 1), Y i ω) P =
      ∑ i ∈ Finset.range (n + 1), a i ^ 2 := fun n ↦ by
    rw [(slaw_maximal hYm hYL2 hYind hYmean n one_pos).2]
    simp [hYvar]
  have hVt : Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i ^ 2) atTop atTop :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun n ↦ sq_nonneg (a n)).1 ha).comp
      (tendsto_add_atTop_nat 1)
  rw [ae_iff]
  by_contra hC
  simp only [not_not] at hC
  obtain ⟨ω0, S0, hS0⟩ := nonempty_of_measure_ne_zero hC
  have hterm : Tendsto (fun n ↦ ε n ω0 * a n) atTop (𝓝 0) := by
    have h1 := (hS0.comp (tendsto_add_atTop_nat 1)).sub hS0
    rw [sub_self] at h1
    refine h1.congr fun n ↦ ?_
    simp [Finset.sum_range_succ]
  obtain ⟨c, hc⟩ : ∃ c, ∀ n, |a n| ≤ c := by
    have h2 : Tendsto (fun n ↦ |a n|) atTop (𝓝 0) := by
      have h3 := hterm.abs
      rw [abs_zero] at h3
      refine h3.congr fun n ↦ ?_
      rcases hsign n ω0 with h | h <;> simp [h]
    obtain ⟨c, hc⟩ := h2.bddAbove_range
    exact ⟨c, fun n ↦ hc ⟨n, rfl⟩⟩
  set D : ℕ → Set Ω :=
    fun m ↦ {ω | ∀ k, |∑ i ∈ Finset.range (k + 1), Y i ω| ≤ (m : ℝ) + 1} with hD
  have hCD : {ω | ∃ S, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ε k ω * a k) atTop (𝓝 S)} ⊆
      ⋃ m, D m := by
    rintro ω ⟨S, hS⟩
    obtain ⟨B, hB⟩ := (hS.comp (tendsto_add_atTop_nat 1)).abs.bddAbove_range
    obtain ⟨m, hm⟩ := exists_nat_ge B
    refine Set.mem_iUnion.2 ⟨m, ?_⟩
    simp only [hD, Set.mem_ofPred_eq]
    intro k
    have hk := hB ⟨k, rfl⟩
    simp only [Function.comp_apply] at hk
    simp only [hY]
    linarith
  have hDmono : Monotone D := fun m m' h ω hω ↦ by
    have hmm : (m : ℝ) ≤ m' := by exact_mod_cast h
    simp only [hD, Set.mem_ofPred_eq] at hω ⊢
    exact fun k ↦ (hω k).trans (by linarith)
  have hhalf : P {ω | ∃ S, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ε k ω * a k) atTop (𝓝 S)} / 2
      < P (⋃ m, D m) :=
    (ENNReal.half_lt_self hC (measure_ne_top _ _)).trans_le (measure_mono hCD)
  obtain ⟨m, hm⟩ :=
    ((tendsto_measure_iUnion_atTop (μ := P) hDmono).eventually (lt_mem_nhds hhalf)).exists
  have hDm0 : P (D m) ≠ 0 := (zero_le.trans_lt hm).ne'
  have hle : ∀ᶠ n in atTop,
      P.real (D m) ≤ ((m : ℝ) + 1 + c) ^ 2 / ∑ i ∈ Finset.range (n + 1), a i ^ 2 := by
    filter_upwards [hVt.eventually_gt_atTop 0] with n hn
    rw [← hV n] at hn ⊢
    have hsub : D m ⊆ {ω | ∀ k ≤ n, |∑ i ∈ Finset.range (k + 1), Y i ω| ≤ (m : ℝ) + 1} := by
      intro ω hω
      simp only [hD, Set.mem_ofPred_eq] at hω ⊢
      exact fun k _ ↦ hω k
    exact (measureReal_mono hsub).trans (slaw_lower_maximal hYm hYind hYmean
      (fun k ω ↦ (hYabs k ω).le.trans (hc k)) n hn (by positivity))
  have h0 : P.real (D m) ≤ 0 :=
    ge_of_tendsto (tendsto_const_nhds.div_atTop hVt) hle
  exact hDm0 ((measureReal_eq_zero_iff (measure_ne_top P _)).1 (le_antisymm h0 measureReal_nonneg))

/-- **Proposition (series with random signs).** Let `ε_1, ε_2, …` be independent fair signs, and
let `a_1, a_2, …` be real numbers. If `∑_n a_n² < ∞`, then `∑_n ε_n a_n` converges almost surely.
If `∑_n a_n² = ∞`, then it diverges almost surely.

In Lean: a fair sign takes the values `1` and `-1`, with `P(ε_n = 1) = 1 / 2`. The first part
applies `slaw_variance_series` to `ε_n a_n`, which has the mean `0` and the variance `a_n²`. The
second part uses `slaw_lower_maximal`, as in the book, but it needs no zero-one law: an event of
positive probability on which the series converges already gives the contradiction. -/
@[book "prop:slaw-rademacher"]
theorem slaw_rademacher [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} (hε : ∀ n, Measurable (ε n))
    (hind : iIndepFun ε P) (hsign : ∀ n ω, ε n ω = 1 ∨ ε n ω = -1)
    (hfair : ∀ n, P {ω | ε n ω = 1} = 1 / 2) (a : ℕ → ℝ) :
    (Summable (fun n ↦ a n ^ 2) →
      ∀ᵐ ω ∂P, ∃ S, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ε k ω * a k) atTop (𝓝 S)) ∧
    (¬ Summable (fun n ↦ a n ^ 2) →
      ∀ᵐ ω ∂P, ¬ ∃ S, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ε k ω * a k) atTop (𝓝 S)) :=
  ⟨slaw_rademacher_conv hε hind hsign hfair, slaw_rademacher_div hε hind hsign hfair⟩

end Math3.P3
