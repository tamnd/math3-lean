/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw
import Math3.N1.Ch14FunctionSeries
import Math3.P1.Ch02ConditionalProbability
import Math3.P1.Ch03RandomVariables

/-!
# P1 Chapter 10: Laws of large numbers

This module states and proves the results of Chapter 10 of the volume P1. A probability space is a
measurable space `Ω` with a measure `P` and `[IsProbabilityMeasure P]`, and a random variable is a
measurable function `X : Ω → ℝ`.

* `llnSampleMean X n` is the mean `X̄ₙ = (X₀ + ⋯ + X_{n-1}) / n` of the first `n` variables.
* The three modes of convergence: `LlnConvInProb` (Mathlib's `TendstoInMeasure`), `LlnConvAS`
  (almost everywhere convergence) and `LlnConvInDist` (by the distribution functions), with
  `lln_as_implies_probability`, `lln_probability_implies_distribution` and the fast convergence
  lemma `lln_fast_convergence`.
* The weak law `lln_weak_law`, Chernoff's bound `lln_chernoff_bound`, Hoeffding's lemma
  `lln_hoeffding_lemma` and Hoeffding's inequality `lln_hoeffding`.
* The strong law `lln_strong_law` (from Mathlib's `strong_law_ae_real`), the strong law with a
  fourth moment `lln_strong_law_fourth_moment` with a full proof, and the frequencies
  `lln_frequency`.
* Monte Carlo integration `llnMonteCarlo`, and the bound on the Bernstein polynomials
  `lln_bernstein_polynomials`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal NNReal Topology

namespace Math3.P1

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The sample mean `X̄ₙ = Sₙ / n` with `Sₙ = X₁ + ⋯ + Xₙ`. In Lean the variables are indexed
from `0`, so `X̄ₙ = (X 0 + ⋯ + X (n - 1)) / n`, and `X̄₀ = 0`. -/
noncomputable def llnSampleMean (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range n, X i ω) / n

/-! ### Modes of convergence -/

/-- Convergence in probability: let `X, X₁, X₂, …` be random variables on one probability
space. The sequence converges in probability to `X` when for each `ε > 0`,
`P(|Xₙ - X| > ε) → 0` as `n → ∞`. -/
@[book "def:convergence-in-probability"]
def LlnConvInProb (P : Measure Ω) (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n => P {ω | ε < |X n ω - Y ω|}) atTop (𝓝 0)

/-- Convergence in probability is Mathlib's `TendstoInMeasure`. -/
theorem llnConvInProb_iff_tendstoInMeasure (P : Measure Ω) (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) :
    LlnConvInProb P X Y ↔ TendstoInMeasure P X atTop Y := by
  rw [tendstoInMeasure_iff_dist]
  constructor
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε / 2) (half_pos hε))
      (fun _ => zero_le) (fun n => measure_mono fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    linarith
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ => zero_le) (fun n => measure_mono fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    exact hω.le

/-- Almost sure convergence: let `X, X₁, X₂, …` be random variables on one probability space.
The sequence converges almost surely to `X` when `P({ω : Xₙ(ω) → X(ω)}) = 1`. -/
@[book "def:almost-sure-convergence"]
def LlnConvAS (P : Measure Ω) (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) : Prop :=
  P {ω | Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))} = 1

/-- Convergence almost everywhere gives almost sure convergence. -/
theorem llnConvAS_of_ae (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) : LlnConvAS P X Y := by
  have h0 : P {ω | Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))}ᶜ = 0 := by
    rw [Set.compl_ofPred]
    exact ae_iff.1 h
  rw [LlnConvAS, measure_congr (ae_eq_univ.2 h0), measure_univ]

/-- For measurable variables, almost sure convergence is Mathlib's convergence almost
everywhere. -/
theorem llnConvAS_iff_ae (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y) :
    LlnConvAS P X Y ↔ ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)) := by
  have hS : MeasurableSet {ω | Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))} :=
    measurableSet_tendsto_fun hX hY
  rw [ae_iff_measure_eq hS.nullMeasurableSet, measure_univ, LlnConvAS]

/-- Convergence in distribution: let `X, X₁, X₂, …` be random variables with the distribution
functions `F, F₁, F₂, …`. The sequence converges in distribution to `X` when `Fₙ(x) → F(x)`
for each `x` at which `F` is continuous.

In Lean: the variables `Xₙ` live on one space `(Ω, P)` and `X` on a space `(Ω', P')`, and the
distribution functions are `rvCdf`. -/
@[book "def:convergence-in-distribution"]
def LlnConvInDist {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (P' : Measure Ω') (Y : Ω' → ℝ) : Prop :=
  ∀ x, ContinuousAt (rvCdf P' Y) x → Tendsto (fun n => rvCdf P (X n) x) atTop (𝓝 (rvCdf P' Y x))

/-- Almost surely implies in probability: if `Xₙ → X` almost surely, then `Xₙ → X` in
probability. -/
@[book "prop:as-implies-probability"]
theorem lln_as_implies_probability (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {Y : Ω → ℝ} (hX : ∀ n, Measurable (X n)) (hY : Measurable Y) (h : LlnConvAS P X Y) :
    LlnConvInProb P X Y :=
  (llnConvInProb_iff_tendstoInMeasure P X Y).2 <|
    tendstoInMeasure_of_tendsto_ae (fun n => (hX n).aestronglyMeasurable)
      ((llnConvAS_iff_ae P hX hY).1 h)

/-- In probability implies in distribution: if `Xₙ → X` in probability, then `Xₙ → X` in
distribution. -/
@[book "prop:lln-probability-implies-distribution"]
theorem lln_probability_implies_distribution (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (h : LlnConvInProb P X Y) : LlnConvInDist P X P Y := by
  intro x hx
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδ, hδx⟩ := Metric.continuousAt_iff.1 hx (η / 2) (half_pos hη)
  have he : 0 < δ / 2 := half_pos hδ
  have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h (δ / 2) he)
  rw [ENNReal.toReal_zero] at hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (half_pos hη)))
  refine ⟨N, fun n hn => ?_⟩
  have hsmall : P.real {ω | δ / 2 < |X n ω - Y ω|} < η / 2 := hN n hn
  have hup : rvCdf P (X n) x ≤ rvCdf P Y (x + δ / 2) + P.real {ω | δ / 2 < |X n ω - Y ω|} := by
    unfold rvCdf
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hc
    push Not at hc
    linarith [hc.1, (abs_le.1 hc.2).1]
  have hlow : rvCdf P Y (x - δ / 2) ≤ rvCdf P (X n) x + P.real {ω | δ / 2 < |X n ω - Y ω|} := by
    unfold rvCdf
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hc
    push Not at hc
    linarith [hc.1, (abs_le.1 hc.2).2]
  have h1 := @hδx (x + δ / 2) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos he]; linarith)
  have h2 := @hδx (x - δ / 2)
    (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos he]; linarith)
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Fast convergence in probability, in the form of almost everywhere convergence. -/
theorem lln_ae_tendsto_of_summable (P : Measure Ω) {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (h : ∀ ε > 0, ∑' n, P {ω | ε < |X n ω - Y ω|} ≠ ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)) := by
  have hk : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ {ω | 1 / ((k : ℝ) + 1) < |X n ω - Y ω|} :=
    fun k => ae_eventually_notMem (h _ (by positivity))
  filter_upwards [ae_all_iff.2 hk] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hkε⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k] with n hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (not_lt.1 hn) hkε

/-- Fast convergence in probability: let `X, X₁, X₂, …` be random variables on one probability
space. If `∑ₙ P(|Xₙ - X| > ε) < ∞` for each `ε > 0`, then `Xₙ → X` almost surely. -/
@[book "lem:lln-fast-convergence"]
theorem lln_fast_convergence (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {Y : Ω → ℝ} (h : ∀ ε > 0, ∑' n, P {ω | ε < |X n ω - Y ω|} ≠ ∞) : LlnConvAS P X Y :=
  llnConvAS_of_ae P (lln_ae_tendsto_of_summable P h)

/-! ### The weak law -/

/-- The weak law of large numbers: let `X₁, X₂, …` be i.i.d. random variables with
`E[X₁²] < ∞`, the mean `μ` and the variance `σ²`. Then for each `ε > 0` and each `n ≥ 1`,
`P(|X̄ₙ - μ| ≥ ε) ≤ σ² / (n ε²)`. In particular `X̄ₙ → μ` in probability.

In Lean: i.i.d. is `iIndepFun X P` with `IdentDistrib (X i) (X 0) P P`, the mean is `P[X 0]` and
the variance is `variance (X 0) P`. -/
@[book "thm:weak-law"]
theorem lln_weak_law (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) :
    (∀ ε > 0, ∀ n : ℕ, 1 ≤ n → P {ω | ε ≤ |llnSampleMean X n ω - P[X 0]|} ≤
      ENNReal.ofReal (variance (X 0) P / (n * ε ^ 2))) ∧
    LlnConvInProb P (llnSampleMean X) (fun _ => P[X 0]) := by
  have hL2i : ∀ i, MemLp (X i) 2 P := fun i => (hident i).memLp_iff.2 hL2
  have hbound : ∀ ε > 0, ∀ n : ℕ, 1 ≤ n → P {ω | ε ≤ |llnSampleMean X n ω - P[X 0]|} ≤
      ENNReal.ofReal (variance (X 0) P / (n * ε ^ 2)) := by
    intro ε hε n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨Z, hZ⟩ : ∃ Z : Ω → ℝ, Z = fun ω => (n : ℝ)⁻¹ * (∑ i ∈ range n, X i) ω := ⟨_, rfl⟩
    have hZL2 : MemLp Z 2 P := by
      rw [hZ]; exact (memLp_finsetSum' _ fun i _ => hL2i i).const_mul _
    have hEZ : P[Z] = P[X 0] := by
      rw [hZ]
      simp only [Finset.sum_apply]
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (hL2i i).integrable one_le_two,
        Finset.sum_congr rfl fun i _ => (hident i).integral_eq, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      field_simp
    have hVZ : variance Z P = variance (X 0) P / n := by
      rw [hZ, variance_const_mul, IndepFun.variance_sum (fun i _ => hL2i i)
        (fun i _ j _ hij => hindep.indepFun hij),
        Finset.sum_congr rfl fun i _ => (hident i).variance_eq, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      field_simp
    have hZω : ∀ ω, Z ω = llnSampleMean X n ω := fun ω => by
      rw [hZ, llnSampleMean]; simp only [Finset.sum_apply]; ring
    have hset : {ω | ε ≤ |llnSampleMean X n ω - P[X 0]|} = {ω | ε ≤ |Z ω - P[Z]|} := by
      rw [hEZ]; simp only [hZω]
    rw [hset]
    refine (meas_ge_le_variance_div_sq hZL2 hε).trans (le_of_eq ?_)
    rw [hVZ, div_div]
  refine ⟨hbound, fun ε hε => ?_⟩
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (variance (X 0) P / (n * ε ^ 2))) atTop
      (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    refine (tendsto_const_div_atTop_nhds_zero_nat (variance (X 0) P / ε ^ 2)).congr fun n => ?_
    rw [div_div, mul_comm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (measure_mono ?_).trans (hbound ε hε n hn)
  exact Set.ofPred_subset_ofPred.2 fun ω hω => le_of_lt hω

/-! ### Chernoff and Hoeffding -/

/-- Chernoff's bound: let `X` be a random variable, let `a ∈ ℝ`, and let `M(t) = E[e^{tX}]` be its
moment generating function. For each `t ≥ 0` with `M(t) < ∞`, `P(X ≥ a) ≤ e^{-ta} M(t)`.

In Lean: `M(t)` is `mgf X P t`, and `M(t) < ∞` is the integrability of `e^{tX}`. -/
@[book "thm:chernoff-bound"]
theorem lln_chernoff_bound (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (a : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (hint : Integrable (fun ω => Real.exp (t * X ω)) P) :
    P.real {ω | a ≤ X ω} ≤ Real.exp (-t * a) * mgf X P t :=
  measure_ge_le_exp_mul_mgf a ht hint

/-- Chernoff's bound, second part: `P(X ≥ a) ≤ inf_{t ≥ 0} e^{-ta} M(t)`.

In Lean: the infimum runs over the `t ≥ 0` with `M(t) < ∞`. -/
@[book "thm:chernoff-bound"]
theorem lln_chernoff_bound_inf (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (a : ℝ) :
    P.real {ω | a ≤ X ω} ≤ ⨅ t : {t : ℝ // 0 ≤ t ∧ Integrable (fun ω => Real.exp (t * X ω)) P},
      Real.exp (-(t : ℝ) * a) * mgf X P t := by
  have : Nonempty {t : ℝ // 0 ≤ t ∧ Integrable (fun ω => Real.exp (t * X ω)) P} :=
    ⟨⟨0, le_rfl, by simp⟩⟩
  exact le_ciInf fun t => measure_ge_le_exp_mul_mgf a t.2.1 t.2.2

/-- Chernoff's bound, third part: let `Sₙ` be the sum of `n` i.i.d. copies of `X`. Then
`P(Sₙ ≥ na) ≤ (inf_{t ≥ 0} e^{-ta} M(t))ⁿ`.

In Lean: the copies are `Y 0, …, Y (n - 1)` with the law of `X = Y 0`, and the infimum runs over
the `t ≥ 0` with `M(t) < ∞`. -/
@[book "thm:chernoff-bound"]
theorem lln_chernoff_bound_sum (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun Y P) (hm : ∀ i, Measurable (Y i))
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (a : ℝ) (n : ℕ) :
    P.real {ω | n * a ≤ ∑ i ∈ range n, Y i ω} ≤
      (⨅ t : {t : ℝ // 0 ≤ t ∧ Integrable (fun ω => Real.exp (t * Y 0 ω)) P},
        Real.exp (-(t : ℝ) * a) * mgf (Y 0) P t) ^ n := by
  have : Nonempty {t : ℝ // 0 ≤ t ∧ Integrable (fun ω => Real.exp (t * Y 0 ω)) P} :=
    ⟨⟨0, le_rfl, by simp⟩⟩
  have hset : {ω | n * a ≤ ∑ i ∈ range n, Y i ω} = {ω | n * a ≤ (∑ i ∈ range n, Y i) ω} := by
    ext ω; simp [Finset.sum_apply]
  have hpt : ∀ t : {t : ℝ // 0 ≤ t ∧ Integrable (fun ω => Real.exp (t * Y 0 ω)) P},
      P.real {ω | n * a ≤ ∑ i ∈ range n, Y i ω} ≤
        (Real.exp (-(t : ℝ) * a) * mgf (Y 0) P t) ^ n := by
    rintro ⟨t, ht, hint⟩
    have hint' : ∀ i ∈ range n, Integrable (fun ω => Real.exp (t * Y i ω)) P := fun i _ =>
      ((hident i).comp (measurable_const_mul t).exp).integrable_iff.2 hint
    have h := measure_ge_le_exp_mul_mgf (X := ∑ i ∈ range n, Y i) (μ := P) (n * a) ht
      (hindep.integrable_exp_mul_sum hm hint')
    rw [hindep.mgf_sum hm, Finset.prod_congr rfl fun i _ =>
      mgf_congr_of_identDistrib (Y i) (Y 0) (hident i) t, Finset.prod_const,
      Finset.card_range] at h
    rw [hset]
    refine h.trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul, show -t * (n * a) = n * (-t * a) by ring]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero]; exact measureReal_le_one
  have hf0 : ∀ t : {t : ℝ // 0 ≤ t ∧ Integrable (fun ω => Real.exp (t * Y 0 ω)) P},
      0 ≤ Real.exp (-(t : ℝ) * a) * mgf (Y 0) P t := fun t =>
    mul_nonneg (Real.exp_pos _).le mgf_nonneg
  have hroot : P.real {ω | n * a ≤ ∑ i ∈ range n, Y i ω} ^ ((n : ℝ)⁻¹) ≤
      ⨅ t : {t : ℝ // 0 ≤ t ∧ Integrable (fun ω => Real.exp (t * Y 0 ω)) P},
        Real.exp (-(t : ℝ) * a) * mgf (Y 0) P t := le_ciInf fun t => by
    calc _ ≤ ((Real.exp (-(t : ℝ) * a) * mgf (Y 0) P t) ^ n) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow measureReal_nonneg (hpt t) (by positivity)
      _ = _ := Real.pow_rpow_inv_natCast (hf0 t) hn.ne'
  calc P.real {ω | n * a ≤ ∑ i ∈ range n, Y i ω}
      = (P.real {ω | n * a ≤ ∑ i ∈ range n, Y i ω} ^ ((n : ℝ)⁻¹)) ^ n :=
        (Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne').symm
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg measureReal_nonneg _) hroot n

/-- Hoeffding's lemma: let `X` be a random variable with `a ≤ X ≤ b` and `E[X] = 0`. Then for
each `t ∈ ℝ`, `E[e^{tX}] ≤ e^{t² (b - a)² / 8}`.

In Lean: `E[e^{tX}]` is `mgf X P t`, and `a ≤ X ≤ b` holds almost surely. -/
@[book "lem:lln-hoeffding-lemma"]
theorem lln_hoeffding_lemma (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} {a b : ℝ}
    (hm : AEMeasurable X P) (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) (h0 : P[X] = 0) (t : ℝ) :
    mgf X P t ≤ Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  refine ((hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm hb h0).mgf_le t).trans_eq ?_
  congr 1
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat,
    div_pow, sq_abs]
  ring

/-- The upper tail of Hoeffding's inequality. -/
theorem lln_hoeffding_upper (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hm : ∀ i, Measurable (X i)) {a b : ℕ → ℝ}
    (hb : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i)) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | s ≤ ∑ i ∈ range n, X i ω - P[fun ω => ∑ i ∈ range n, X i ω]} ≤
      Real.exp (-2 * s ^ 2 / ∑ i ∈ range n, (b i - a i) ^ 2) := by
  have hint : ∀ i, Integrable (X i) P := fun i =>
    Integrable.of_mem_Icc (a i) (b i) (hm i).aemeasurable (hb i)
  have hY : iIndepFun (fun i => (fun x => x - P[X i]) ∘ X i) P := by
    have h := hindep.comp (γ := fun _ => ℝ) (fun i (x : ℝ) => x - P[X i])
      (fun i => measurable_id.sub_const (P[X i]))
    exact h
  have hsg : ∀ i ∈ range n,
      HasSubgaussianMGF ((fun x => x - P[X i]) ∘ X i) ((‖b i - a i‖₊ / 2) ^ 2) P :=
    fun i _ => hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable (hb i)
  have hsub := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY hsg hs
  have hE : P[fun ω => ∑ i ∈ range n, X i ω] = ∑ i ∈ range n, P[X i] :=
    integral_finsetSum _ fun i _ => hint i
  have hset : {ω | s ≤ ∑ i ∈ range n, X i ω - P[fun ω => ∑ i ∈ range n, X i ω]} =
      {ω | s ≤ ∑ i ∈ range n, ((fun x => x - P[X i]) ∘ X i) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Function.comp_apply, hE, Finset.sum_sub_distrib]
  have hcoe : ((∑ i ∈ range n, (‖b i - a i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) =
      (∑ i ∈ range n, (b i - a i) ^ 2) / 4 := by
    rw [NNReal.coe_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, div_pow, sq_abs]
    norm_num
  rw [hset]
  refine hsub.trans_eq ?_
  rw [hcoe]
  congr 1
  generalize ∑ i ∈ range n, (b i - a i) ^ 2 = S
  rcases eq_or_ne S 0 with h | h
  · simp [h]
  · rw [div_eq_div_iff (mul_ne_zero two_ne_zero (div_ne_zero h (by norm_num))) h]
    ring

/-- Hoeffding's inequality: let `X₁, …, Xₙ` be independent random variables with
`aᵢ ≤ Xᵢ ≤ bᵢ`, and let `Sₙ = X₁ + ⋯ + Xₙ`. Then for each `s > 0`,
`P(Sₙ - E[Sₙ] ≥ s) ≤ exp(-2 s² / ∑ᵢ (bᵢ - aᵢ)²)`, and the same bound holds for
`P(Sₙ - E[Sₙ] ≤ -s)`.

In Lean: the variables are the first `n` of a family `X 0, X 1, …` with `iIndepFun X P`, and the
bounds hold almost surely. -/
@[book "thm:hoeffding"]
theorem lln_hoeffding (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hm : ∀ i, Measurable (X i)) {a b : ℕ → ℝ}
    (hb : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i)) {s : ℝ} (hs : 0 < s) :
    P.real {ω | s ≤ ∑ i ∈ range n, X i ω - P[fun ω => ∑ i ∈ range n, X i ω]} ≤
      Real.exp (-2 * s ^ 2 / ∑ i ∈ range n, (b i - a i) ^ 2) ∧
    P.real {ω | ∑ i ∈ range n, X i ω - P[fun ω => ∑ i ∈ range n, X i ω] ≤ -s} ≤
      Real.exp (-2 * s ^ 2 / ∑ i ∈ range n, (b i - a i) ^ 2) := by
  refine ⟨lln_hoeffding_upper P hindep hm hb hs.le, ?_⟩
  have hneg := lln_hoeffding_upper P (n := n) (X := fun i ω => -X i ω) (a := fun i => -b i)
    (b := fun i => -a i) (hindep.comp (fun _ x => -x) (fun _ => measurable_neg))
    (fun i => (hm i).neg) (fun i => (hb i).mono fun ω h => ⟨neg_le_neg h.2, neg_le_neg h.1⟩)
    hs.le
  have hS : ∑ i ∈ range n, (-a i - -b i) ^ 2 = ∑ i ∈ range n, (b i - a i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  have hset : {ω | ∑ i ∈ range n, X i ω - P[fun ω => ∑ i ∈ range n, X i ω] ≤ -s} =
      {ω | s ≤ ∑ i ∈ range n, -X i ω - P[fun ω => ∑ i ∈ range n, -X i ω]} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, integral_neg]
    constructor <;> intro h <;> linarith
  rw [hset, ← hS]
  exact hneg

/-- Hoeffding's inequality for the mean: if the `Xᵢ` are i.i.d. with values in `[a, b]` and the
mean `μ`, then for each `ε > 0`, `P(|X̄ₙ - μ| ≥ ε) ≤ 2 exp(-2 n ε² / (b - a)²)`.

In Lean: `n ≥ 1`, and only the independence, the bounds (almost surely) and the common mean are
used. -/
@[book "thm:hoeffding"]
theorem lln_hoeffding_mean (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hm : ∀ i, Measurable (X i)) {a b μ : ℝ}
    (hb : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc a b) (hmean : ∀ i, P[X i] = μ) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |llnSampleMean X n ω - μ|} ≤ 2 * Real.exp (-2 * n * ε ^ 2 / (b - a) ^ 2) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := lln_hoeffding P (n := n) (a := fun _ => a) (b := fun _ => b) hindep hm hb
    (mul_pos hnpos hε)
  have hE : P[fun ω => ∑ i ∈ range n, X i ω] = n * μ := by
    rw [integral_finsetSum _ fun i _ => Integrable.of_mem_Icc a b (hm i).aemeasurable (hb i)]
    simp [hmean]
  have hexp : Real.exp (-2 * (n * ε) ^ 2 / ∑ i ∈ range n, (b - a) ^ 2) =
      Real.exp (-2 * n * ε ^ 2 / (b - a) ^ 2) := by
    congr 1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rcases eq_or_ne ((b - a) ^ 2) 0 with h | h
    · simp [h]
    · rw [div_eq_div_iff (mul_ne_zero hnpos.ne' h) h]
      ring
  rw [hE, hexp] at h1 h2
  have hsub : {ω | ε ≤ |llnSampleMean X n ω - μ|} ⊆
      {ω | n * ε ≤ ∑ i ∈ range n, X i ω - n * μ} ∪
        {ω | ∑ i ∈ range n, X i ω - n * μ ≤ -(n * ε)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have heq : llnSampleMean X n ω - μ = (∑ i ∈ range n, X i ω - n * μ) / n := by
      rw [llnSampleMean, sub_div, mul_div_cancel_left₀ μ hnpos.ne']
    rw [heq, abs_div, abs_of_pos hnpos, le_div_iff₀ hnpos] at hω
    rcases le_abs.1 hω with h | h
    · left; linarith
    · right; linarith
  calc P.real {ω | ε ≤ |llnSampleMean X n ω - μ|}
      ≤ P.real ({ω | n * ε ≤ ∑ i ∈ range n, X i ω - n * μ} ∪
          {ω | ∑ i ∈ range n, X i ω - n * μ ≤ -(n * ε)}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-! ### The strong law -/

/-- The strong law of large numbers: let `X₁, X₂, …` be i.i.d. random variables with
`E[|X₁|] < ∞` and the mean `μ`. Then `X̄ₙ → μ` almost surely.

In Lean: i.i.d. is `iIndepFun X P` with `IdentDistrib (X i) (X 0) P P`, and the mean is
`P[X 0]`. -/
@[book "thm:strong-law"]
theorem lln_strong_law (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint : Integrable (X 0) P) : LlnConvAS P (llnSampleMean X) (fun _ => P[X 0]) :=
  llnConvAS_of_ae P (strong_law_ae_real X hint (fun _ _ hij => hindep.indepFun hij) hident)

/-- The powers `fᵏ` with `k ≤ 4` of a function in `L⁴` are integrable. -/
theorem lln_integrable_pow (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : MemLp f 4 P) {k : ℕ} (hk : k ≤ 4) : Integrable (fun ω => f ω ^ k) P := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  have hfk : MemLp f k P := hf.mono_exponent (by exact_mod_cast hk)
  exact (hfk.integrable_norm_pow hk0.ne').mono' (hf.aestronglyMeasurable.pow k)
    (ae_of_all _ fun ω => le_of_eq (norm_pow _ _))

/-- For `f` in `L⁴`, `(E[f²])² ≤ E[f⁴]`. -/
theorem lln_sq_integral_sq_le (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : MemLp f 4 P) : P[fun ω => f ω ^ 2] ^ 2 ≤ P[fun ω => f ω ^ 4] := by
  obtain ⟨v, hv⟩ : ∃ v, v = P[fun ω => f ω ^ 2] := ⟨_, rfl⟩
  have h2 := lln_integrable_pow P hf (k := 2) (by norm_num)
  have h4 := lln_integrable_pow P hf (k := 4) (by norm_num)
  have hnn : 0 ≤ P[fun ω => (f ω ^ 2 - v) ^ 2] := integral_nonneg fun ω => sq_nonneg _
  have e : (fun ω => (f ω ^ 2 - v) ^ 2) = fun ω => f ω ^ 4 - (2 * v * f ω ^ 2 - v ^ 2) := by
    funext ω; ring
  rw [e, integral_sub h4 ((h2.const_mul (2 * v)).sub' (integrable_const _)),
    integral_sub (h2.const_mul (2 * v)) (integrable_const _), integral_const_mul,
    integral_const, ← hv] at hnn
  simp only [probReal_univ, one_smul] at hnn
  rw [← hv]
  nlinarith

/-- The moment step: if `f` and `g` are independent, in `L⁴`, with the mean `0`, then
`E[(f + g)²] = E[f²] + E[g²]` and `E[(f + g)⁴] = E[f⁴] + 6 E[f²] E[g²] + E[g⁴]`. -/
theorem lln_moment_step (P : Measure Ω) [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hfg : IndepFun f g P) (hf : MemLp f 4 P) (hg : MemLp g 4 P) (hf0 : P[f] = 0)
    (hg0 : P[g] = 0) :
    P[fun ω => (f ω + g ω) ^ 2] = P[fun ω => f ω ^ 2] + P[fun ω => g ω ^ 2] ∧
    P[fun ω => (f ω + g ω) ^ 4] = P[fun ω => f ω ^ 4] +
      6 * (P[fun ω => f ω ^ 2] * P[fun ω => g ω ^ 2]) + P[fun ω => g ω ^ 4] := by
  have hadd : ∀ {u v : Ω → ℝ}, Integrable u P → Integrable v P →
      Integrable (fun ω => u ω + v ω) P := fun hu hv => hu.add hv
  have iF : ∀ k ≤ 4, Integrable (fun ω => f ω ^ k) P := fun k hk => lln_integrable_pow P hf hk
  have iG : ∀ k ≤ 4, Integrable (fun ω => g ω ^ k) P := fun k hk => lln_integrable_pow P hg hk
  have ind : ∀ a b : ℕ, IndepFun (fun ω => f ω ^ a) (fun ω => g ω ^ b) P := fun a b =>
    hfg.comp (measurable_id.pow_const a) (measurable_id.pow_const b)
  have iFG : ∀ a ≤ 4, ∀ b ≤ 4, Integrable (fun ω => f ω ^ a * g ω ^ b) P := fun a ha b hb =>
    (ind a b).integrable_mul (iF a ha) (iG b hb)
  have eFG : ∀ a b : ℕ, P[fun ω => f ω ^ a * g ω ^ b] =
      P[fun ω => f ω ^ a] * P[fun ω => g ω ^ b] := fun a b =>
    (ind a b).integral_mul_eq_mul_integral (hf.aestronglyMeasurable.pow a)
      (hg.aestronglyMeasurable.pow b)
  have hf1 : P[fun ω => f ω ^ 1] = 0 := by simpa using hf0
  have hg1 : P[fun ω => g ω ^ 1] = 0 := by simpa using hg0
  have I11 : Integrable (fun ω => 2 * (f ω ^ 1 * g ω ^ 1)) P :=
    (iFG 1 (by norm_num) 1 (by norm_num)).const_mul 2
  have I31 : Integrable (fun ω => 4 * (f ω ^ 3 * g ω ^ 1)) P :=
    (iFG 3 (by norm_num) 1 (by norm_num)).const_mul 4
  have I22 : Integrable (fun ω => 6 * (f ω ^ 2 * g ω ^ 2)) P :=
    (iFG 2 (by norm_num) 2 (by norm_num)).const_mul 6
  have I13 : Integrable (fun ω => 4 * (f ω ^ 1 * g ω ^ 3)) P :=
    (iFG 1 (by norm_num) 3 (by norm_num)).const_mul 4
  have F2 := iF 2 (by norm_num)
  have F4 := iF 4 (by norm_num)
  have G2 := iG 2 (by norm_num)
  have G4 := iG 4 (by norm_num)
  constructor
  · have e : (fun ω => (f ω + g ω) ^ 2) =
        fun ω => f ω ^ 2 + 2 * (f ω ^ 1 * g ω ^ 1) + g ω ^ 2 := by
      funext ω; ring
    rw [e, integral_add (hadd F2 I11) G2, integral_add F2 I11, integral_const_mul, eFG, hf1, hg1]
    ring
  · have e : (fun ω => (f ω + g ω) ^ 4) = fun ω => f ω ^ 4 + 4 * (f ω ^ 3 * g ω ^ 1) +
        6 * (f ω ^ 2 * g ω ^ 2) + 4 * (f ω ^ 1 * g ω ^ 3) + g ω ^ 4 := by
      funext ω; ring
    rw [e, integral_add (hadd (hadd (hadd F4 I31) I22) I13) G4,
      integral_add (hadd (hadd F4 I31) I22) I13, integral_add (hadd F4 I31) I22,
      integral_add F4 I31, integral_const_mul, integral_const_mul, integral_const_mul, eFG, eFG,
      eFG, hf1, hg1]
    ring

/-- The strong law with a fourth moment: let `X₁, X₂, …` be independent random variables with
the same mean `μ`, and suppose that `E[(Xᵢ - μ)⁴] ≤ K` for all `i`, for a constant `K`. Then
`X̄ₙ → μ` almost surely.

In Lean: the variables are measurable and in `L⁴`, so that the fourth moments are finite. -/
@[book "thm:strong-law-fourth-moment"]
theorem lln_strong_law_fourth_moment (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {μ K : ℝ} (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hL4 : ∀ i, MemLp (X i) 4 P) (hmean : ∀ i, P[X i] = μ)
    (hK : ∀ i, P[fun ω => (X i ω - μ) ^ 4] ≤ K) :
    LlnConvAS P (llnSampleMean X) (fun _ => μ) := by
  have hK0 : 0 ≤ K := (integral_nonneg fun ω => by positivity).trans (hK 0)
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → Ω → ℝ, ∀ i ω, Y i ω = X i ω - μ := ⟨_, fun _ _ => rfl⟩
  have hYfun : ∀ i, Y i = X i - fun _ => μ := fun i => funext fun ω => hY i ω
  have hYind : iIndepFun Y P := by
    have hYc : Y = fun i => (fun x => x - μ) ∘ X i := funext fun i => funext fun ω => hY i ω
    rw [hYc]
    exact hindep.comp (fun _ x => x - μ) (fun _ => measurable_id.sub_const μ)
  have hYm : ∀ i, Measurable (Y i) := fun i => by rw [hYfun]; exact (hmeas i).sub measurable_const
  have hY4 : ∀ i, MemLp (Y i) 4 P := fun i => by rw [hYfun]; exact (hL4 i).sub (memLp_const μ)
  have hY0 : ∀ i, P[Y i] = 0 := fun i => by
    rw [show Y i = fun ω => X i ω - μ from funext (hY i),
      integral_sub ((hL4 i).integrable (by norm_num)) (integrable_const μ), hmean i]
    simp
  have hYK : ∀ i, P[fun ω => Y i ω ^ 4] ≤ K := fun i => by
    have : (fun ω => Y i ω ^ 4) = fun ω => (X i ω - μ) ^ 4 := funext fun ω => by rw [hY]
    rw [this]; exact hK i
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Ω → ℝ, ∀ n, T n = ∑ i ∈ range n, Y i := ⟨_, fun _ => rfl⟩
  have hTω : ∀ n ω, T n ω = ∑ i ∈ range n, Y i ω := fun n ω => by rw [hT, Finset.sum_apply]
  have hTY : ∀ n, IndepFun (T n) (Y n) P := fun n => by
    rw [hT]; exact hYind.indepFun_sum_range_succ hYm n
  have hT4 : ∀ n, MemLp (T n) 4 P := fun n => by
    rw [hT]; exact memLp_finsetSum' _ fun i _ => hY4 i
  have hT0 : ∀ n, P[T n] = 0 := fun n => by
    simp only [hTω]
    rw [integral_finsetSum _ fun i _ => (hY4 i).integrable (by norm_num)]
    simp [hY0]
  have key : ∀ n : ℕ, P[fun ω => T n ω ^ 2] = ∑ i ∈ range n, P[fun ω => Y i ω ^ 2] ∧
      P[fun ω => T n ω ^ 4] ≤ 3 * (n : ℝ) ^ 2 * K := by
    intro n
    induction n with
    | zero => simp [hTω]
    | succ n ih =>
      obtain ⟨e2, e4⟩ := lln_moment_step P (hTY n) (hT4 n) (hY4 n) (hT0 n) (hY0 n)
      have hs : ∀ k : ℕ, (fun ω => T (n + 1) ω ^ k) = fun ω => (T n ω + Y n ω) ^ k :=
        fun k => funext fun ω => by rw [hTω, hTω, Finset.sum_range_succ]
      refine ⟨by rw [hs, e2, ih.1, Finset.sum_range_succ], ?_⟩
      rw [hs, e4, ih.1, Finset.sum_mul]
      have hv : ∀ i, 0 ≤ P[fun ω => Y i ω ^ 2] := fun i => integral_nonneg fun ω => sq_nonneg _
      have hvv : ∀ i, P[fun ω => Y i ω ^ 2] ^ 2 ≤ K := fun i =>
        (lln_sq_integral_sq_le P (hY4 i)).trans (hYK i)
      have hprod : ∑ i ∈ range n, P[fun ω => Y i ω ^ 2] * P[fun ω => Y n ω ^ 2] ≤ n * K := by
        calc _ ≤ ∑ i ∈ range n, K := Finset.sum_le_sum fun i _ => by
              nlinarith [hv i, hv n, hvv i, hvv n,
                sq_nonneg (P[fun ω => Y i ω ^ 2] - P[fun ω => Y n ω ^ 2])]
          _ = n * K := by simp
      have h4 := hYK n
      push_cast
      nlinarith [ih.2]
  have hT4int : ∀ n, Integrable (fun ω => T n ω ^ 4) P := fun n =>
    lln_integrable_pow P (hT4 n) le_rfl
  have hbound : ∀ n : ℕ, 1 ≤ n → ∀ ε > 0,
      P.real {ω | ε < |llnSampleMean X n ω - μ|} ≤ 3 * (n : ℝ) ^ 2 * K / (n * ε) ^ 4 := by
    intro n hn ε hε
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hsub : {ω | ε < |llnSampleMean X n ω - μ|} ⊆ {ω | (n * ε) ^ 4 ≤ T n ω ^ 4} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have heq : llnSampleMean X n ω - μ = T n ω / n := by
        rw [llnSampleMean, hTω]
        simp only [hY, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [sub_div, mul_div_cancel_left₀ μ hnpos.ne']
      rw [heq, abs_div, abs_of_pos hnpos, lt_div_iff₀ hnpos] at hω
      rw [← Even.pow_abs (by decide : Even 4) (T n ω)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => by positivity : 0 ≤ᵐ[P] fun ω => T n ω ^ 4) (hT4int n) ((n * ε) ^ 4)
    rw [le_div_iff₀ (by positivity)]
    calc P.real {ω | ε < |llnSampleMean X n ω - μ|} * (n * ε) ^ 4
        ≤ P.real {ω | (n * ε) ^ 4 ≤ T n ω ^ 4} * (n * ε) ^ 4 :=
          mul_le_mul_of_nonneg_right (measureReal_mono hsub) (by positivity)
      _ ≤ 3 * (n : ℝ) ^ 2 * K := by rw [mul_comm]; exact hmk.trans (key n).2
  refine lln_fast_convergence P fun ε hε => ?_
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 + 12 * K / ε ^ 4 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by
    rw [hC]; linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hK0)
      (by positivity : (0 : ℝ) ≤ ε ^ 4)]
  have hreal : ∀ n : ℕ, 1 ≤ n → 3 * (n : ℝ) ^ 2 * K / (n * ε) ^ 4 ≤ C / ((n : ℝ) + 1) ^ 2 := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hCe : C * (n * ε) ^ 4 = (n * ε) ^ 4 + 12 * K * n ^ 4 := by
      rw [hC]; field_simp
    rw [hCe]
    have h1 : ((n : ℝ) + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
    have h2 : 3 * (n : ℝ) ^ 2 * K * ((n : ℝ) + 1) ^ 2 ≤ 3 * n ^ 2 * K * (4 * n ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity) hK0)
    nlinarith [pow_nonneg (mul_nonneg hnpos.le hε.le) 4]
  have hsum : Summable (fun n : ℕ => C / ((n : ℝ) + 1) ^ 2) := by
    have := ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left C
    simpa [div_eq_mul_inv] using this
  refine ne_top_of_le_ne_top (b := ∑' n : ℕ, ENNReal.ofReal (C / ((n : ℝ) + 1) ^ 2)) ?_
    (tsum_le_tsum (Pi.le_def.2 fun n => ?_))
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => div_nonneg (by linarith) (by positivity)) hsum]
    exact ENNReal.ofReal_ne_top
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · calc P _ ≤ 1 := prob_le_one
        _ ≤ _ := by
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [Nat.cast_zero, zero_add, one_pow, div_one]
          exact hC1
    · rw [← ofReal_measureReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal ((hbound n hn ε hε).trans (hreal n hn))

open Classical in
/-- Frequencies converge to probabilities: let `A₁, A₂, …` be independent events with the same
probability `p`, and let `Nₙ` be the number of `i ≤ n` with `Aᵢ`. Then `Nₙ / n → p` almost
surely.

In Lean: the events are `A 0, A 1, …`, independence is `CpMutuallyIndependent`, and `Nₙ` counts
the `i < n` with `ω ∈ A i`. -/
@[book "cor:lln-frequency"]
theorem lln_frequency (P : Measure Ω) [IsProbabilityMeasure P] {A : ℕ → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (hind : CpMutuallyIndependent P A) {p : ℝ}
    (hp : ∀ i, P.real (A i) = p) :
    LlnConvAS P (fun n ω => (((Finset.range n).filter fun i => ω ∈ A i).card : ℝ) / n)
      (fun _ => p) := by
  have hI : iIndepFun (fun i => (A i).indicator fun _ => (1 : ℝ)) P :=
    ((cpMutuallyIndependent_iff_iIndepSet P hA).1 hind).iIndepFun_indicator
  obtain ⟨I, hIdef⟩ : ∃ I : ℕ → Ω → ℝ, I = fun i => (A i).indicator fun _ => (1 : ℝ) :=
    ⟨_, rfl⟩
  rw [← hIdef] at hI
  have hp01 : 0 ≤ p ∧ p ≤ 1 := by rw [← hp 0]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hIm : ∀ i, Measurable (I i) := fun i => by
    rw [hIdef]; exact measurable_const.indicator (hA i)
  have hIval : ∀ i ω, I i ω = 0 ∨ I i ω = 1 := fun i ω => by
    rw [hIdef]; by_cases h : ω ∈ A i <;> simp [h]
  have hI4 : ∀ i, MemLp (I i) 4 P := fun i =>
    MemLp.of_bound (hIm i).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rcases hIval i ω with h | h <;> simp [h])
  have hmean : ∀ i, P[I i] = p := fun i => by
    rw [hIdef]
    simp only
    rw [integral_indicator_const _ (hA i), smul_eq_mul, mul_one, hp]
  have hK : ∀ i, P[fun ω => (I i ω - p) ^ 4] ≤ 1 := fun i => by
    have hle : ∀ ω, (I i ω - p) ^ 4 ≤ 1 := fun ω => by
      have h2 : (I i ω - p) ^ 2 ≤ 1 := by
        rcases hIval i ω with h | h <;> rw [h] <;> nlinarith [hp01.1, hp01.2]
      calc (I i ω - p) ^ 4 = ((I i ω - p) ^ 2) ^ 2 := by ring
        _ ≤ 1 := pow_le_one₀ (sq_nonneg _) h2
    have hmono := integral_mono_of_nonneg (μ := P) (f := fun ω => (I i ω - p) ^ 4)
      (g := fun _ => (1 : ℝ)) (ae_of_all _ fun ω => by positivity) (integrable_const _)
      (ae_of_all _ hle)
    refine hmono.trans_eq ?_
    simp
  have h := lln_strong_law_fourth_moment P hI hIm hI4 hmean hK
  have hfun : llnSampleMean I =
      fun n ω => (((Finset.range n).filter fun i => ω ∈ A i).card : ℝ) / n := by
    funext n ω
    simp [llnSampleMean, hIdef, Set.indicator_apply, Finset.sum_boole]
  rw [hfun] at h
  exact h

/-! ### Monte Carlo integration -/

/-- One step of the running mean: after `i - 1` values with the mean `ȳ`, the value `y` gives
`i` values with the mean `ȳ + (y - ȳ) / i`. The state is the pair `(i - 1, ȳ)`. -/
noncomputable def llnMeanStep (s : ℕ × ℝ) (y : ℝ) : ℕ × ℝ :=
  (s.1 + 1, s.2 + (y - s.2) / ((s.1 : ℝ) + 1))

/-- Monte Carlo integration with an error bar: given `g` on `[a, b]` with `m ≤ g ≤ M`, a count
`n` and a risk `δ`, set `ȳ = 0`; for `i = 1, 2, …, n`, draw `u` uniform in `[a, b]`, set
`y = (b - a) g(u)` and `ȳ = ȳ + (y - ȳ) / i`; set `ε = (b - a)(M - m) √(ln(2/δ) / (2n))`; return
the estimate `ȳ` and the error bar `ε`.

In Lean: the random draws `u` are an input, a list of `n` points, and `n` is its length. The
result is the pair `(ȳ, ε)`. -/
@[book "alg:monte-carlo"]
noncomputable def llnMonteCarlo (g : ℝ → ℝ) (a b m M δ : ℝ) (draws : List ℝ) : ℝ × ℝ :=
  (((draws.map fun u => (b - a) * g u).foldl llnMeanStep (0, 0)).2,
    (b - a) * (M - m) * Real.sqrt (Real.log (2 / δ) / (2 * draws.length)))

/-- The running mean of `llnMeanStep`, from the state `(k, z)`: after the values `ys`, the count is
`k + |ys|` and the mean `ȳ` has `ȳ (k + |ys|) = k z + ∑ ys`. -/
theorem llnMeanStep_foldl (ys : List ℝ) (k : ℕ) (z : ℝ) :
    (ys.foldl llnMeanStep (k, z)).1 = k + ys.length ∧
    (ys.foldl llnMeanStep (k, z)).2 * ((k : ℝ) + ys.length) = k * z + ys.sum := by
  induction ys generalizing k z with
  | nil => simp [mul_comm]
  | cons y ys ih =>
    obtain ⟨h1, h2⟩ := ih (k + 1) (z + (y - z) / ((k : ℝ) + 1))
    have h1' : (ys.foldl llnMeanStep (llnMeanStep (k, z) y)).1 = k + 1 + ys.length := h1
    have h2' : (ys.foldl llnMeanStep (llnMeanStep (k, z) y)).2 * (((k + 1 : ℕ) : ℝ) + ys.length) =
        ((k + 1 : ℕ) : ℝ) * (z + (y - z) / ((k : ℝ) + 1)) + ys.sum := h2
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [List.foldl_cons, List.length_cons, List.sum_cons]
    refine ⟨by rw [h1']; omega, ?_⟩
    push_cast at h2' ⊢
    rw [show (k : ℝ) + (ys.length + 1) = k + 1 + ys.length by ring, h2']
    field_simp
    ring

/-- The estimate of `llnMonteCarlo` is the mean `(y₁ + ⋯ + yₙ) / n` of the values
`yᵢ = (b - a) g(uᵢ)`. -/
theorem llnMonteCarlo_fst (g : ℝ → ℝ) (a b m M δ : ℝ) (draws : List ℝ) :
    (llnMonteCarlo g a b m M δ draws).1 =
      (draws.map fun u => (b - a) * g u).sum / draws.length := by
  cases draws with
  | nil => simp [llnMonteCarlo]
  | cons u us =>
    obtain ⟨-, h2⟩ := llnMeanStep_foldl ((u :: us).map fun u => (b - a) * g u) 0 0
    simp only [Nat.cast_zero, zero_add, zero_mul, List.length_map] at h2
    exact eq_div_of_mul_eq (by rw [List.length_cons, Nat.cast_succ]; positivity) h2

/-! ### Bernstein polynomials -/

/-- Bernstein polynomials by the weak law: let `f` be continuous on `[0, 1]`, with `|f| ≤ M`. Let
`ε > 0`, and let `δ > 0` be such that `|f(s) - f(t)| ≤ ε` whenever `|s - t| < δ`. Then for all
`n ≥ 1` and all `x ∈ [0, 1]`, `|Bₙ f(x) - f(x)| ≤ ε + M / (2 n δ²)`. So `Bₙ f → f` uniformly on
`[0, 1]`.

In Lean: `Bₙ f` is `N1.fsBernstein f n`, the bounds hold for `s, t ∈ [0, 1]`, and the uniform
convergence is `N1.FsUniform`. -/
@[book "prop:bernstein-polynomials"]
theorem lln_bernstein_polynomials {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {M ε δ : ℝ}
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M) (hε : 0 < ε) (hδ : 0 < δ)
    (hfδ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |s - t| < δ → |f s - f t| ≤ ε) :
    (∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |N1.fsBernstein f n x - f x| ≤ ε + M / (2 * n * δ ^ 2)) ∧
    N1.FsUniform (Set.Icc 0 1) (N1.fsBernstein f) f := by
  refine ⟨fun n hn x hx => ?_, (N1.fs_weierstrass_approximation f).2 hf⟩
  obtain ⟨hs0, -, hs2⟩ := N1.fs_bernstein_moments hn x
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : ∀ k ∈ range (n + 1), 0 ≤ N1.fsBernsteinBasis n k x := fun k _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))
      (pow_nonneg (sub_nonneg.2 hx.2) _)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  have hc : 0 ≤ 2 * M / δ ^ 2 := div_nonneg (by linarith) (by positivity)
  have hpt : ∀ k ∈ range (n + 1),
      |f (k / n) - f x| ≤ ε + 2 * M / δ ^ 2 * ((k / n : ℝ) - x) ^ 2 := by
    intro k hk
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hk01 : (k / n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ hkn hnpos.le⟩
    by_cases hd : |(k / n : ℝ) - x| < δ
    · have h1 := hfδ _ hk01 x hx hd
      have h2 : 0 ≤ 2 * M / δ ^ 2 * ((k / n : ℝ) - x) ^ 2 := mul_nonneg hc (sq_nonneg _)
      linarith
    · push Not at hd
      have hsq : δ ^ 2 ≤ ((k / n : ℝ) - x) ^ 2 := by
        rw [← sq_abs ((k / n : ℝ) - x)]; exact pow_le_pow_left₀ hδ.le hd 2
      have h1 : 2 * M ≤ 2 * M / δ ^ 2 * ((k / n : ℝ) - x) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hsq (by linarith)
      have h2 : |f (k / n) - f x| ≤ |f (k / n)| + |f x| := abs_sub _ _
      linarith [hM _ hk01, hM x hx]
  calc |N1.fsBernstein f n x - f x|
      = |∑ k ∈ range (n + 1), (f (k / n) - f x) * N1.fsBernsteinBasis n k x| := by
        congr 1
        rw [N1.fsBernstein]
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hs0, mul_one]
    _ ≤ ∑ k ∈ range (n + 1), |f (k / n) - f x| * N1.fsBernsteinBasis n k x := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
        rw [abs_mul, abs_of_nonneg (hb k hk)]
    _ ≤ ∑ k ∈ range (n + 1),
          (ε + 2 * M / δ ^ 2 * ((k / n : ℝ) - x) ^ 2) * N1.fsBernsteinBasis n k x :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hpt k hk) (hb k hk)
    _ = ε * ∑ k ∈ range (n + 1), N1.fsBernsteinBasis n k x + 2 * M / δ ^ 2 *
          ∑ k ∈ range (n + 1), ((k / n : ℝ) - x) ^ 2 * N1.fsBernsteinBasis n k x := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ε + 2 * M / δ ^ 2 * (x * (1 - x) / n) := by rw [hs0, hs2, mul_one]
    _ ≤ ε + M / (2 * n * δ ^ 2) := by
        have hx4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
        have h1 : 2 * M / δ ^ 2 * (x * (1 - x) / n) ≤ 2 * M / δ ^ 2 * (1 / 4 / n) :=
          mul_le_mul_of_nonneg_left (by gcongr) hc
        have h2 : 2 * M / δ ^ 2 * (1 / 4 / n) = M / (2 * n * δ ^ 2) := by
          field_simp
          ring
        linarith

end Math3.P1
