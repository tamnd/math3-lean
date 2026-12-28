/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Convex.Function
import Math3.Core

/-!
# P3 Chapter 2: Expectation as an integral

This module states and proves results of Chapter 2 of the volume P3.

* The change of variables formula for the law of a random element.
* Lyapunov's inequality.
* Uniform integrability as a limit of tail means, its two other forms, and sufficient conditions.
* De la Vallée Poussin's criterion, with a convex nondecreasing `G`.
* Vitali's convergence theorem, by Mathlib's `tendsto_Lp_finite_of_tendstoInMeasure`.
* Wald's identity for nonnegative terms.
* Convergence in mean, almost sure convergence along a subsequence, and the six implications
  between the modes of convergence.
* Scheffé's lemma, with the total variation distance of two laws with densities.
* The formula for the mass that escapes.
* The distance `E[min(|X - Y|, 1)]` for convergence in probability.
* The change of probability by a density, and the means and laws under it.

Not stated here: the counterexamples between the modes of convergence, and the two algorithms
(the empirical tail mean and the simulation of the modes), which are programs.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section ChangeVariables

/-- **Theorem (change of variables).** Let `X` be a random element of a measurable space
`(E, ℰ)` with the law `μ_X`, and let `g : E → ℝ` be measurable. 1. If `g ≥ 0`, then
`E[g(X)] = ∫_E g dμ_X`, where both sides can be `+∞`. 2. The variable `g(X)` is integrable if
and only if `g` is integrable against `μ_X`, and then `E[g(X)] = ∫_E g dμ_X`.

In Lean: the law is `P.map X`, and the mean of a nonnegative `g(X)` is a lower Lebesgue integral.
The formula of part 2 holds without the integrability, since both sides are `0` without it. -/
@[book "thm:pexp-change-variables"]
theorem pexp_change_variables {E : Type*} [MeasurableSpace E] (P : Measure Ω) {X : Ω → E}
    (hX : Measurable X) {g : E → ℝ} (hg : Measurable g) :
    ((∀ x, 0 ≤ g x) →
      ∫⁻ ω, ENNReal.ofReal (g (X ω)) ∂P = ∫⁻ x, ENNReal.ofReal (g x) ∂(P.map X)) ∧
    (Integrable (fun ω => g (X ω)) P ↔ Integrable g (P.map X)) ∧
    ∫ ω, g (X ω) ∂P = ∫ x, g x ∂(P.map X) :=
  ⟨fun _ => (lintegral_map hg.ennreal_ofReal hX).symm,
    (integrable_map_measure hg.aestronglyMeasurable hX.aemeasurable).symm,
    (integral_map hX.aemeasurable hg.aestronglyMeasurable).symm⟩

end ChangeVariables

section Lyapunov

/-- **Proposition (Lyapunov's inequality).** Let `X` be a random variable and
`0 < p < q < ∞`. Then `(E|X|^p)^(1/p) ≤ (E|X|^q)^(1/q)` in `[0, ∞]`. So
`p ↦ (E|X|^p)^(1/p)` is nondecreasing, and a random variable with a finite moment of order `q` has
finite moments of each order `p < q`.

In Lean: the moments are lower Lebesgue integrals of `‖X‖ₑ ^ p`, by Mathlib's
`eLpNorm_le_eLpNorm_of_exponent_le`. -/
@[book "prop:pexp-lyapunov"]
theorem pexp_lyapunov [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEStronglyMeasurable X P)
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) ^ (1 / p) ≤ (∫⁻ ω, ‖X ω‖ₑ ^ q ∂P) ^ (1 / q) ∧
      ((∫⁻ ω, ‖X ω‖ₑ ^ q ∂P) < ∞ → (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) < ∞) := by
  have hq : 0 < q := hp.trans hpq
  have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := X)
    (ENNReal.ofReal_le_ofReal hpq.le : ENNReal.ofReal p ≤ ENNReal.ofReal q)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top hX,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top hX,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hq.le] at h
  refine ⟨h, fun hB => ?_⟩
  have h1 : (∫⁻ ω, ‖X ω‖ₑ ^ q ∂P) ^ (1 / q) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hB.ne
  exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 1 / p)).1 (h.trans_lt h1)

end Lyapunov

section UniformIntegrability

variable {ι : Type*}

/-- The tail mean `E[|X| 1{|X| > K}]` of a random variable at the level `K`. -/
noncomputable def pexpTailMean (P : Measure Ω) (X : Ω → ℝ) (K : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, {ω | K < |X ω|}.indicator (fun ω => ‖X ω‖ₑ) ω ∂P

/-- A family `(X_i)` is uniformly integrable when `sup_i E[|X_i| 1{|X_i| > K}] → 0` as
`K → ∞`. This is the definition of the chapter. -/
def pexpUnifIntegrable (P : Measure Ω) (X : ι → Ω → ℝ) : Prop :=
  Tendsto (fun K : ℝ => ⨆ i, pexpTailMean P (X i) K) atTop (𝓝 0)

theorem pexp_eLpNorm_indicator_eq (P : Measure Ω) (X : Ω → ℝ) (C : ℝ≥0)
    (hX : AEStronglyMeasurable X P) :
    eLpNorm ({x | C ≤ ‖X x‖₊}.indicator X) 1 P =
      ∫⁻ ω, {ω | (C : ℝ) ≤ |X ω|}.indicator (fun ω => ‖X ω‖ₑ) ω ∂P := by
  rw [eLpNorm_one_eq_lintegral_eNorm
    (hX.indicator₀ (nullMeasurableSet_le aemeasurable_const hX.aemeasurable.nnNorm))]
  refine lintegral_congr fun ω => ?_
  have hC : C ≤ ‖X ω‖₊ ↔ (C : ℝ) ≤ |X ω| := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  by_cases h : (C : ℝ) ≤ |X ω|
  · simp [h, hC.2 h]
  · simp [h, mt hC.1 h]

/-- The definition by tail means is the form of uniform integrability with a level `C` of
Mathlib. -/
theorem pexp_unifIntegrable_iff_spec (P : Measure Ω) (X : ι → Ω → ℝ)
    (hX : ∀ i, AEStronglyMeasurable (X i) P) :
    pexpUnifIntegrable P X ↔ ∀ ε > 0, ∃ C : ℝ≥0, ∀ i,
      eLpNorm ({x | C ≤ ‖X i x‖₊}.indicator (X i)) 1 P ≤ ε := by
  have key : ∀ (i : ι) (C : ℝ≥0), eLpNorm ({x | C ≤ ‖X i x‖₊}.indicator (X i)) 1 P =
      ∫⁻ ω, {ω | (C : ℝ) ≤ |X i ω|}.indicator (fun ω => ‖X i ω‖ₑ) ω ∂P :=
    fun i C => pexp_eLpNorm_indicator_eq P (X i) C (hX i)
  simp_rw [key]
  constructor
  · intro h ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 h) ε hε)
    refine ⟨(K + 1).toNNReal, fun i => le_trans ?_
      ((le_iSup (fun i => pexpTailMean P (X i) K) i).trans (hK K le_rfl))⟩
    refine lintegral_mono fun ω =>
      indicator_le_indicator_of_subset (fun x hx => ?_) (fun _ => zero_le) ω
    simp only [mem_ofPred_eq] at hx ⊢
    have : K + 1 ≤ ((K + 1).toNNReal : ℝ) := Real.le_coe_toNNReal _
    linarith
  · intro h
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨C, hC⟩ := h ε hε
    refine eventually_atTop.2 ⟨(C : ℝ), fun K hK => iSup_le fun i => le_trans ?_ (hC i)⟩
    refine lintegral_mono fun ω =>
      indicator_le_indicator_of_subset (fun x hx => ?_) (fun _ => zero_le) ω
    simp only [mem_ofPred_eq] at hx ⊢
    linarith

/-- For measurable variables on a finite measure space, the definition by tail means is
Mathlib's `UniformIntegrable X 1 P`. -/
theorem pexp_unifIntegrable_iff_uniformIntegrable [IsFiniteMeasure P] {X : ι → Ω → ℝ}
    (hX : ∀ i, AEStronglyMeasurable (X i) P) :
    pexpUnifIntegrable P X ↔ UniformIntegrable X 1 P := by
  rw [pexp_unifIntegrable_iff_spec P X hX, uniformIntegrable_iff le_rfl ENNReal.one_ne_top]
  exact ⟨fun h => ⟨hX, h⟩, fun h => h.2⟩

/-- **Proposition (two forms of uniform integrability).** A family `(X_i)_{i ∈ I}` is uniformly
integrable if and only if both of these hold: 1. it is bounded in `L¹`: `sup_i E|X_i| < ∞`;
2. it is uniformly absolutely continuous: for each `ε > 0` there is `δ > 0` such that `P(A) < δ`
implies `E[|X_i| 1_A] < ε` for each `i`. -/
@[book "prop:pexp-ui-forms"]
theorem pexp_ui_forms [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX : ∀ i, AEStronglyMeasurable (X i) P) :
    pexpUnifIntegrable P X ↔ (⨆ i, ∫⁻ ω, ‖X i ω‖ₑ ∂P) < ∞ ∧
      ∀ ε > 0, ∃ δ > 0, ∀ i (A : Set Ω), MeasurableSet A → P A < δ →
        ∫⁻ ω in A, ‖X i ω‖ₑ ∂P < ε := by
  rw [pexp_unifIntegrable_iff_uniformIntegrable hX]
  have h1 : ∀ i, eLpNorm (X i) 1 P = ∫⁻ ω, ‖X i ω‖ₑ ∂P := fun i =>
    eLpNorm_one_eq_lintegral_eNorm (hX i)
  have h2 : ∀ i (A : Set Ω), eLpNorm (X i) 1 (P.restrict A) = ∫⁻ ω in A, ‖X i ω‖ₑ ∂P :=
    fun i A => eLpNorm_one_eq_lintegral_eNorm (hX i).restrict
  have hmin : ∀ a : ℝ≥0∞, 0 < a → 0 < min a 1 / 2 ∧ min a 1 / 2 < a := fun a ha => by
    have h0 : min a 1 ≠ 0 := (lt_min ha one_pos).ne'
    have ht : min a 1 ≠ ∞ := ((min_le_right a 1).trans_lt ENNReal.one_lt_top).ne
    exact ⟨ENNReal.half_pos h0, (ENNReal.half_lt_self h0 ht).trans_le (min_le_left a 1)⟩
  constructor
  · intro h
    refine ⟨by simpa only [h1] using h.iSup_eLpNorm_lt, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hδ'⟩ := unifIntegrable_iff'.1 h.unifIntegrable _ (hmin ε hε).1
    refine ⟨δ, hδ, fun i A hA hPA => ?_⟩
    rw [← h2]
    exact (hδ' i A hA hPA.le).trans_lt (hmin ε hε).2
  · rintro ⟨hb, hc⟩
    refine ⟨unifIntegrable_iff'.2 fun ε hε => ?_, by simpa only [h1] using hb⟩
    obtain ⟨δ, hδ, hδ'⟩ := hc ε hε
    refine ⟨min δ 1 / 2, (hmin δ hδ).1, fun i A hA hPA => ?_⟩
    rw [h2]
    exact (hδ' i A hA (hPA.trans_lt (hmin δ hδ).2)).le

/-- The pointwise bound `|x| 1{|x| > K} ≤ |x|^p K^(1-p)` for `p ≥ 1` and `K > 0`. -/
theorem pexp_tail_le_rpow {x K p : ℝ} (hK : 0 < K) (hp : 1 ≤ p) (hx : K < |x|) :
    ‖x‖ₑ ≤ ‖x‖ₑ ^ p * ENNReal.ofReal (K ^ (1 - p)) := by
  have hx0 : 0 < |x| := hK.trans hx
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) (by linarith),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc |x| = |x| ^ p * |x| ^ (1 - p) := by
        rw [← Real.rpow_add hx0, add_sub_cancel, Real.rpow_one]
    _ ≤ |x| ^ p * K ^ (1 - p) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hK hx.le (by linarith)) (by positivity)

/-- **Proposition (sufficient conditions for uniform integrability).** 1. A finite family of
integrable random variables is uniformly integrable. 2. If `|X_i| ≤ Y` for each `i` and
`E[Y] < ∞`, then `(X_i)` is uniformly integrable. 3. If `sup_i E|X_i|^p < ∞` for some `p > 1`,
then `(X_i)` is uniformly integrable. -/
@[book "prop:pexp-bounded-lp-ui"]
theorem pexp_bounded_lp_ui [IsProbabilityMeasure P] :
    (∀ {ι : Type u} [Finite ι] (X : ι → Ω → ℝ), (∀ i, Integrable (X i) P) →
      pexpUnifIntegrable P X) ∧
    (∀ {ι : Type u} (X : ι → Ω → ℝ) (Y : Ω → ℝ), (∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ Y ω) →
      Integrable Y P → pexpUnifIntegrable P X) ∧
    (∀ {ι : Type u} (X : ι → Ω → ℝ) (p : ℝ), 1 < p → (⨆ i, ∫⁻ ω, ‖X i ω‖ₑ ^ p ∂P) < ∞ →
      pexpUnifIntegrable P X) := by
  have hfin : ∀ {ι : Type u} [Finite ι] (X : ι → Ω → ℝ), (∀ i, Integrable (X i) P) →
      pexpUnifIntegrable P X := fun X hX =>
    (pexp_unifIntegrable_iff_uniformIntegrable fun i => (hX i).aestronglyMeasurable).2
      (uniformIntegrable_finite le_rfl ENNReal.one_ne_top fun i =>
        memLp_one_iff_integrable.2 (hX i))
  refine ⟨hfin, fun X Y hXY hY => ?_, fun X p hp hM => ?_⟩
  · have hY1 : pexpUnifIntegrable P (fun _ : PUnit.{u + 1} => Y) := hfin _ fun _ => hY
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hY1
      (fun _ => zero_le) fun K => iSup_le fun i => le_iSup_of_le PUnit.unit ?_
    refine lintegral_mono_ae ?_
    filter_upwards [hXY i] with ω hω
    by_cases h : K < |X i ω|
    · have hY' : K < |Y ω| := h.trans_le (hω.trans (le_abs_self _))
      simp only [Set.indicator_apply, mem_ofPred_eq, h, hY', ite_true]
      exact eNorm_le_iff_norm_le.2
        (by simpa only [Real.norm_eq_abs] using hω.trans (le_abs_self _))
    · simp only [Set.indicator_apply, mem_ofPred_eq, h, ite_false]
      exact zero_le
  · set M := ⨆ i, ∫⁻ ω, ‖X i ω‖ₑ ^ p ∂P
    have hbound : ∀ K : ℝ, 0 < K → ∀ i,
        pexpTailMean P (X i) K ≤ M * ENNReal.ofReal (K ^ (1 - p)) := by
      intro K hK i
      calc pexpTailMean P (X i) K
          ≤ ∫⁻ ω, ‖X i ω‖ₑ ^ p * ENNReal.ofReal (K ^ (1 - p)) ∂P := by
            refine lintegral_mono fun ω => ?_
            by_cases h : K < |X i ω|
            · simp only [Set.indicator_apply, mem_ofPred_eq, h, ite_true]
              exact pexp_tail_le_rpow hK hp.le h
            · simp only [Set.indicator_apply, mem_ofPred_eq, h, ite_false]
              exact zero_le
        _ = (∫⁻ ω, ‖X i ω‖ₑ ^ p ∂P) * ENNReal.ofReal (K ^ (1 - p)) :=
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ ≤ M * ENNReal.ofReal (K ^ (1 - p)) :=
            mul_le_mul_left (le_iSup (fun i => ∫⁻ ω, ‖X i ω‖ₑ ^ p ∂P) i) _
    have hpow : Tendsto (fun K : ℝ => K ^ (1 - p)) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (y := p - 1) (by linarith)
      simpa only [neg_sub] using this
    have h2 := ENNReal.tendsto_ofReal hpow
    rw [ENNReal.ofReal_zero] at h2
    have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr hM.ne)
    rw [mul_zero] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (Eventually.of_forall fun _ => zero_le)
      ((eventually_gt_atTop 0).mono fun K hK => iSup_le fun i => hbound K hK i)

/-- **Theorem (Vitali's convergence theorem).** Let `X_1, X_2, …` be integrable random variables
with `X_n → X` in probability. Then these two statements are equivalent: 1. the family `(X_n)` is
uniformly integrable; 2. `X` is integrable and `E|X_n - X| → 0`. If they hold, then
`E[X_n] → E[X]`.

In Lean: the limit `X` is `Z`. -/
@[book "thm:pexp-vitali"]
theorem pexp_vitali [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hX : ∀ n, Integrable (X n) P) (hconv : TendstoInMeasure P X atTop Z) :
    (pexpUnifIntegrable P X ↔
      Integrable Z P ∧ Tendsto (fun n => ∫⁻ ω, ‖X n ω - Z ω‖ₑ ∂P) atTop (𝓝 0)) ∧
    (pexpUnifIntegrable P X → Tendsto (fun n => ∫ ω, X n ω ∂P) atTop (𝓝 (∫ ω, Z ω ∂P))) := by
  have hU : pexpUnifIntegrable P X ↔ UniformIntegrable X 1 P :=
    pexp_unifIntegrable_iff_uniformIntegrable fun n => (hX n).aestronglyMeasurable
  have hZm : AEStronglyMeasurable Z P :=
    hconv.aestronglyMeasurable fun n => (hX n).aestronglyMeasurable
  have hL : ∀ n, ∫⁻ ω, ‖X n ω - Z ω‖ₑ ∂P = eLpNorm (X n - Z) 1 P := fun n => by
    rw [eLpNorm_one_eq_lintegral_eNorm ((hX n).aestronglyMeasurable.sub hZm)]
    rfl
  have hfwd : pexpUnifIntegrable P X →
      Integrable Z P ∧ Tendsto (fun n => ∫⁻ ω, ‖X n ω - Z ω‖ₑ ∂P) atTop (𝓝 0) := by
    intro h
    have hui := hU.1 h
    have hZ : Integrable Z P := hui.integrable_of_tendstoInMeasure hconv
    refine ⟨hZ, ?_⟩
    simp_rw [hL]
    exact tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
      (fun n => (hX n).aestronglyMeasurable) (memLp_one_iff_integrable.2 hZ) hui.unifIntegrable
      hconv
  refine ⟨⟨hfwd, fun ⟨hZ, hc⟩ => hU.2 ?_⟩, fun h => ?_⟩
  · simp_rw [hL] at hc
    refine ⟨unifIntegrable_of_tendsto_Lp le_rfl ENNReal.one_ne_top
      (fun n => memLp_one_iff_integrable.2 (hX n)) (memLp_one_iff_integrable.2 hZ) hc, ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 hc) 1 one_pos)
    refine lt_of_le_of_lt (b := (∑ n ∈ Finset.range N, eLpNorm (X n) 1 P) +
      (eLpNorm Z 1 P + 1)) (iSup_le fun n => ?_) ?_
    · rcases lt_or_ge n N with hn | hn
      · exact le_add_right (Finset.single_le_sum (f := fun n => eLpNorm (X n) 1 P)
          (fun _ _ => zero_le) (Finset.mem_range.2 hn))
      · refine le_add_left ?_
        calc eLpNorm (X n) 1 P = eLpNorm (Z + (X n - Z)) 1 P := by rw [add_sub_cancel]
          _ ≤ eLpNorm Z 1 P + eLpNorm (X n - Z) 1 P :=
              eLpNorm_add_le le_rfl
          _ ≤ eLpNorm Z 1 P + 1 := by gcongr; exact hN n hn
    · refine ENNReal.add_lt_top.2 ⟨ENNReal.sum_lt_top.2 fun n _ =>
        (memLp_one_iff_integrable.2 (hX n)).eLpNorm_lt_top, ENNReal.add_lt_top.2
        ⟨(memLp_one_iff_integrable.2 hZ).eLpNorm_lt_top, ENNReal.one_lt_top⟩⟩
  · obtain ⟨hZ, hc⟩ := hfwd h
    exact tendsto_integral_of_L1 Z hZ.aestronglyMeasurable (Eventually.of_forall hX) hc

/-- The "if" part of de la Vallée Poussin's criterion: if `G(x)/x → ∞` and
`sup_i E[G(|X_i|)] < ∞`, then the family is uniformly integrable. The means `E[G(|X_i|)]` are
lower Lebesgue integrals of `ENNReal.ofReal (G |X_i|)`. -/
theorem pexp_vallee_poussin_if {X : ι → Ω → ℝ} {G : ℝ → ℝ}
    (hG : Tendsto (fun x => G x / x) atTop atTop)
    (hM : (⨆ i, ∫⁻ ω, ENNReal.ofReal (G |X i ω|) ∂P) < ∞) : pexpUnifIntegrable P X := by
  set C := ⨆ i, ∫⁻ ω, ENNReal.ofReal (G |X i ω|) ∂P with hC
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε1 : min ε 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set d : ℝ := (min ε 1).toReal with hd_def
  have hd : 0 < d := ENNReal.toReal_pos (lt_min hε one_pos).ne' hε1
  set M : ℝ := (C.toReal + 1) / d with hM_def
  have hM0 : 0 < M := div_pos (by positivity) hd
  have hdM : d * M = C.toReal + 1 := by
    rw [hM_def]
    field_simp
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 (hG.eventually_ge_atTop M)
  filter_upwards [eventually_ge_atTop (max K0 0)] with K hK
  refine iSup_le fun i => ?_
  calc pexpTailMean P (X i) K
      ≤ ∫⁻ ω, ENNReal.ofReal (1 / M) * ENNReal.ofReal (G |X i ω|) ∂P := by
        refine lintegral_mono fun ω => ?_
        by_cases h : K < |X i ω|
        · simp only [Set.indicator_apply, mem_ofPred_eq, h, ite_true]
          have hx0 : 0 < |X i ω| := lt_of_le_of_lt ((le_max_right _ _).trans hK) h
          have hGx : M ≤ G |X i ω| / |X i ω| :=
            hK0 _ ((le_max_left _ _).trans (hK.trans h.le))
          rw [le_div_iff₀ hx0] at hGx
          rw [← ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hM0]
          linarith [mul_comm M |X i ω|]
        · simp only [Set.indicator_apply, mem_ofPred_eq, h, ite_false]
          exact zero_le
    _ = ENNReal.ofReal (1 / M) * ∫⁻ ω, ENNReal.ofReal (G |X i ω|) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (1 / M) * C := by
        gcongr
        exact le_iSup (fun i => ∫⁻ ω, ENNReal.ofReal (G |X i ω|) ∂P) i
    _ ≤ ε := by
        rw [← ENNReal.ofReal_toReal hM.ne, ← ENNReal.ofReal_mul (by positivity)]
        calc ENNReal.ofReal (1 / M * C.toReal) ≤ ENNReal.ofReal d := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [one_div_mul_eq_div, div_le_iff₀ hM0, hdM]
              linarith
          _ = min ε 1 := ENNReal.ofReal_toReal hε1
          _ ≤ ε := min_le_left _ _

/-- The "only if" part of de la Vallée Poussin's criterion, with `G` nonnegative, nondecreasing
and convex: `G(x) = ∑_k (x - K_k)^+`, where `sup_i E[|X_i| 1{|X_i| > K_k}] ≤ 2^(-k)`. -/
theorem pexp_vallee_poussin_only_if {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P)
    (h : pexpUnifIntegrable P X) :
    ∃ G : ℝ → ℝ, (∀ x, 0 ≤ G x) ∧ Monotone G ∧ ConvexOn ℝ univ G ∧
      Tendsto (fun x => G x / x) atTop atTop ∧
      (⨆ i, ∫⁻ ω, ENNReal.ofReal (G |X i ω|) ∂P) < ∞ := by
  have hε : ∀ k : ℕ, 0 < (2⁻¹ : ℝ≥0∞) ^ k := fun k =>
    ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) k
  choose A hA using fun k => eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 h) _ (hε k))
  obtain ⟨K, hKA, hK0, hKk⟩ : ∃ K : ℕ → ℝ, (∀ k, A k ≤ K k) ∧ (∀ k, 0 ≤ K k) ∧
      ∀ k : ℕ, (k : ℝ) ≤ K k :=
    ⟨fun k => max (A k) 0 + k, fun k => le_add_of_le_of_nonneg (le_max_left _ _) k.cast_nonneg,
      fun k => add_nonneg (le_max_right _ _) k.cast_nonneg,
      fun k => le_add_of_nonneg_left (le_max_right _ _)⟩
  have hs : ∀ x : ℝ, Summable fun k => max (x - K k) 0 := fun x =>
    summable_of_ne_finset_zero (s := Finset.range ⌈x⌉₊) fun k hk => by
      rw [Finset.mem_range, not_lt] at hk
      have hxk : x ≤ K k :=
        (Nat.le_ceil x).trans (((Nat.cast_le (α := ℝ)).2 hk).trans (hKk k))
      exact max_eq_right (by linarith)
  refine ⟨fun x => ∑' k, max (x - K k) 0, fun x => tsum_nonneg fun k => le_max_right _ _,
    fun x y hxy => (hs x).tsum_le_tsum (fun k => by gcongr) (hs y), ?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    rw [← tsum_mul_left, ← tsum_mul_left, ← ((hs x).mul_left a).tsum_add ((hs y).mul_left b)]
    refine (hs _).tsum_le_tsum (fun k => max_le ?_ ?_)
      (((hs x).mul_left a).add ((hs y).mul_left b))
    · have hlin : a * x + b * y - K k = a * (x - K k) + b * (y - K k) := by
        linear_combination (K k) * hab
      rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  · refine tendsto_atTop.2 fun b => ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (b + 1)
    filter_upwards [eventually_ge_atTop (max (∑ k ∈ Finset.range m, K k) 1)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hx)
    have hS : ∑ k ∈ Finset.range m, K k ≤ x := (le_max_left _ _).trans hx
    have h1 : ∑ k ∈ Finset.range m, max (x - K k) 0 ≤ ∑' k, max (x - K k) 0 :=
      (hs x).sum_le_tsum _ fun k _ => le_max_right _ _
    have h2 : ∑ k ∈ Finset.range m, (x - K k) ≤ ∑ k ∈ Finset.range m, max (x - K k) 0 :=
      Finset.sum_le_sum fun k _ => le_max_left _ _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    rw [le_div_iff₀ hx0]
    calc b * x ≤ ((m : ℝ) - 1) * x :=
          mul_le_mul_of_nonneg_right (by linarith) hx0.le
      _ = m * x - x := by ring
      _ ≤ ∑' k, max (x - K k) 0 := by linarith
  · refine lt_of_le_of_lt (b := ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) (iSup_le fun i => ?_) ?_
    · calc ∫⁻ ω, ENNReal.ofReal (∑' k, max (|X i ω| - K k) 0) ∂P
          = ∫⁻ ω, ∑' k, ENNReal.ofReal (max (|X i ω| - K k) 0) ∂P :=
            lintegral_congr fun ω =>
              ENNReal.ofReal_tsum_of_nonneg (fun k => le_max_right _ _) (hs _)
        _ = ∑' k, ∫⁻ ω, ENNReal.ofReal (max (|X i ω| - K k) 0) ∂P :=
            lintegral_tsum (f := fun k ω => ENNReal.ofReal (max (|X i ω| - K k) 0)) fun k =>
              (((continuous_abs.measurable.comp_aemeasurable (hX i)).sub_const (K k)).max
                aemeasurable_const).ennreal_ofReal
        _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := by
            refine tsum_le_tsum fun k => ?_
            calc ∫⁻ ω, ENNReal.ofReal (max (|X i ω| - K k) 0) ∂P
                ≤ pexpTailMean P (X i) (K k) := by
                  unfold pexpTailMean
                  refine lintegral_mono fun ω => ?_
                  by_cases hk : K k < |X i ω|
                  · simp only [Set.indicator_apply, mem_ofPred_eq, hk, ite_true]
                    rw [Real.eNorm_eq_ofReal_abs]
                    exact ENNReal.ofReal_le_ofReal
                      (max_le (by linarith [hK0 k]) (abs_nonneg _))
                  · rw [not_lt] at hk
                    rw [max_eq_right (show |X i ω| - K k ≤ 0 by linarith)]
                    simp
              _ ≤ ⨆ j, pexpTailMean P (X j) (K k) :=
                  le_iSup (fun j => pexpTailMean P (X j) (K k)) i
              _ ≤ (2⁻¹ : ℝ≥0∞) ^ k := hA k _ (hKA k)
    · rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.ofNat_lt_top

/-- **Theorem (the de la Vallée Poussin criterion).** A family `(X_i)_{i ∈ I}` is uniformly
integrable if and only if there is a function `G : [0, ∞) → [0, ∞)` with `G(x)/x → ∞` as
`x → ∞` and `sup_i E[G(|X_i|)] < ∞`. The function `G` can be chosen convex and nondecreasing.

In Lean: the variables are almost everywhere measurable, `G` is a real function, and the means
`E[G(|X_i|)]` are lower Lebesgue integrals of `ENNReal.ofReal (G |X_i|)`. The first clause is
the equivalence; the second gives, for a uniformly integrable family, a `G` that is also
nonnegative, nondecreasing and convex. -/
@[book "thm:pexp-vallee-poussin"]
theorem pexp_vallee_poussin {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    (pexpUnifIntegrable P X ↔ ∃ G : ℝ → ℝ, Tendsto (fun x => G x / x) atTop atTop ∧
      (⨆ i, ∫⁻ ω, ENNReal.ofReal (G |X i ω|) ∂P) < ∞) ∧
    (pexpUnifIntegrable P X → ∃ G : ℝ → ℝ, (∀ x, 0 ≤ G x) ∧ Monotone G ∧ ConvexOn ℝ univ G ∧
      Tendsto (fun x => G x / x) atTop atTop ∧
      (⨆ i, ∫⁻ ω, ENNReal.ofReal (G |X i ω|) ∂P) < ∞) := by
  refine ⟨⟨fun h => ?_, fun ⟨G, hG, hM⟩ => pexp_vallee_poussin_if hG hM⟩,
    pexp_vallee_poussin_only_if hX⟩
  obtain ⟨G, -, -, -, hG, hM⟩ := pexp_vallee_poussin_only_if hX h
  exact ⟨G, hG, hM⟩

end UniformIntegrability

section RandomSum

open ProbabilityTheory

/-- A sum over the first `n` indices as a series of terms cut off at `n`. -/
theorem pexp_tsum_ite_lt (a : ℕ → ℝ≥0∞) (n : ℕ) :
    ∑' i, (if i < n then a i else 0) = ∑ i ∈ Finset.range n, a i := by
  rw [tsum_eq_sum (s := Finset.range n) fun i hi => by
    rw [Finset.mem_range] at hi
    simp [hi]]
  exact Finset.sum_congr rfl fun i hi => by
    rw [Finset.mem_range] at hi
    simp [hi]

/-- **Proposition (Wald's identity for nonnegative terms).** Let `X_1, X_2, … ≥ 0` be random
variables with one common mean `μ ∈ [0, ∞]`, and let `N` be a random variable with values in
`{0, 1, 2, …}`. Suppose that for each `i ≥ 1`, `X_i` is independent of the event `{N ≥ i}`.
Then `E[∑_{i=1}^N X_i] = μ E[N]` in `[0, ∞]`, with the rule `0 · ∞ = 0`.

In Lean: the terms are numbered from `0`, so `X i` is the book's `X_{i+1}`, and it is independent
of the indicator of the event `{i < N}`. The terms take values in `[0, ∞]`, and the means are
lower Lebesgue integrals; the rule `0 · ∞ = 0` is the product of `ℝ≥0∞`. -/
@[book "prop:pexp-random-sum"]
theorem pexp_random_sum {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ i, Measurable (X i)) {m : ℝ≥0∞}
    (hm : ∀ i, ∫⁻ ω, X i ω ∂P = m) {N : Ω → ℕ} (hN : Measurable N)
    (hind : ∀ i, IndepFun (X i) ({ω | i < N ω}.indicator (1 : Ω → ℝ≥0∞)) P) :
    ∫⁻ ω, ∑ i ∈ Finset.range (N ω), X i ω ∂P = m * ∫⁻ ω, (N ω : ℝ≥0∞) ∂P := by
  have hA : ∀ i, MeasurableSet {ω | i < N ω} := fun i => hN (measurableSet_Ioi (a := i))
  have hI : ∀ i, Measurable ({ω | i < N ω}.indicator (1 : Ω → ℝ≥0∞)) := fun i =>
    measurable_one.indicator (hA i)
  have h1 : ∀ ω, ∑ i ∈ Finset.range (N ω), X i ω =
      ∑' i, X i ω * {ω | i < N ω}.indicator 1 ω := by
    intro ω
    rw [← pexp_tsum_ite_lt]
    refine tsum_congr fun i => ?_
    by_cases h : i < N ω <;> simp [h]
  have h2 : ∀ ω, (N ω : ℝ≥0∞) = ∑' i, {ω | i < N ω}.indicator (1 : Ω → ℝ≥0∞) ω := by
    intro ω
    rw [show (N ω : ℝ≥0∞) = ∑ i ∈ Finset.range (N ω), (1 : ℝ≥0∞) by simp, ← pexp_tsum_ite_lt]
    refine tsum_congr fun i => ?_
    by_cases h : i < N ω <;> simp [h]
  simp_rw [h1, h2]
  rw [lintegral_tsum (f := fun i ω => X i ω * {ω | i < N ω}.indicator 1 ω)
      fun i => ((hX i).mul (hI i)).aemeasurable,
    lintegral_tsum (f := fun i ω => {ω | i < N ω}.indicator (1 : Ω → ℝ≥0∞) ω)
      fun i => (hI i).aemeasurable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [← hm i]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hX i) (hI i) (hind i)

end RandomSum

section Modes

/-- **Definition (convergence in mean).** Let `p ≥ 1`, and let `X_1, X_2, …` and `X` be random
variables on one probability space with finite moments of order `p`. Then `X_n → X` in `L^p`, or
in mean of order `p`, when `E|X_n - X|^p → 0`. For `p = 1` this is convergence in mean, and for
`p = 2` it is convergence in mean square.

In Lean: the condition `E|X_n - X|^p → 0`, with the moments as lower Lebesgue integrals. The
side conditions `p ≥ 1` and finite moments are left to the user. -/
@[book "def:pexp-convergence-mean"]
def pexpTendstoInMean (P : Measure Ω) (p : ℝ) (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) : Prop :=
  Tendsto (fun n => ∫⁻ ω, ‖X n ω - Z ω‖ₑ ^ p ∂P) atTop (𝓝 0)

/-- **Proposition (a subsequence converges almost surely).** 1. If `X_n → X` in probability, then
there are indices `n_1 < n_2 < ⋯` with `X_{n_k} → X` almost surely. 2. `X_n → X` in probability if
and only if each subsequence of `(X_n)` has a further subsequence that converges to `X` almost
surely. -/
@[book "prop:pexp-subsequence"]
theorem pexp_subsequence [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hX : ∀ n, AEStronglyMeasurable (X n) P) :
    (TendstoInMeasure P X atTop Z → ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂P, Tendsto (fun k => X (ns k) ω) atTop (𝓝 (Z ω))) ∧
    (TendstoInMeasure P X atTop Z ↔ ∀ ns : ℕ → ℕ, StrictMono ns → ∃ ns' : ℕ → ℕ,
      StrictMono ns' ∧ ∀ᵐ ω ∂P, Tendsto (fun k => X (ns (ns' k)) ω) atTop (𝓝 (Z ω))) :=
  ⟨fun h => h.exists_seq_tendsto_ae, exists_seq_tendstoInMeasure_atTop_iff hX⟩

/-- **Theorem (the modes of convergence).** Let `X_1, X_2, …` and `X` be random variables on one
probability space, and let `p ≥ 1`. 1. If `X_n → X` almost surely, then `X_n → X` in
probability. 2. If `X_n → X` in `L^p`, then `X_n → X` in probability. 3. If `X_n → X` in
probability, then `X_n → X` in distribution. 4. If `X_n → X` in probability, then a subsequence
converges almost surely. 5. If `X_n → X` in probability and `(|X_n|^p)` is uniformly integrable,
then `X_n → X` in `L^p`. 6. If `X_n → c` in distribution for a constant `c`, then `X_n → c` in
probability. No other implication holds in general. The spikes converge almost surely and not in
`L^1`; the typewriter converges in each `L^p` and not almost surely; the flip converges in
distribution and not in probability.

In Lean: the limit `X` is `Z`. Convergence in probability is Mathlib's `TendstoInMeasure`, and
convergence in distribution is Mathlib's `TendstoInDistribution`. Convergence in `L^p` is
`pexpTendstoInMean`. The uniform integrability of `(|X_n|^p)` is Mathlib's
`UniformIntegrable X p`, which bounds `E[|X_n|^p 1_A]` uniformly in the same way.

Partial: The six implications are proved. The clause that no other implication holds and the
three counterexamples are not proved in Lean. -/
@[book "thm:pexp-modes"]
theorem pexp_modes [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hX : ∀ n, AEStronglyMeasurable (X n) P) (hZ : AEStronglyMeasurable Z P) {p : ℝ}
    (hp : 1 ≤ p) :
    ((∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))) → TendstoInMeasure P X atTop Z) ∧
    (pexpTendstoInMean P p X Z → TendstoInMeasure P X atTop Z) ∧
    (TendstoInMeasure P X atTop Z → TendstoInDistribution X atTop Z (fun _ => P) P) ∧
    (TendstoInMeasure P X atTop Z → ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂P, Tendsto (fun k => X (ns k) ω) atTop (𝓝 (Z ω))) ∧
    (TendstoInMeasure P X atTop Z → UniformIntegrable X (ENNReal.ofReal p) P →
      pexpTendstoInMean P p X Z) ∧
    (∀ c : ℝ, TendstoInDistribution X atTop (fun _ => c) (fun _ => P) P →
      TendstoInMeasure P X atTop fun _ => c) := by
  have hp0 : 0 < p := by linarith
  have hp1 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hE : ∀ n, ∫⁻ ω, ‖X n ω - Z ω‖ₑ ^ p ∂P = eLpNorm (X n - Z) (ENNReal.ofReal p) P ^ p := by
    intro n
    rw [eLpNorm_eq_eLpNorm' hp1 ENNReal.ofReal_ne_top ((hX n).sub hZ),
      ENNReal.toReal_ofReal hp0.le]
    exact lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp0
  refine ⟨tendstoInMeasure_of_tendsto_ae hX, fun h => ?_,
    fun h => h.tendstoInDistribution fun n => (hX n).aemeasurable,
    fun h => h.exists_seq_tendsto_ae, fun h hui => ?_, fun c hc => ?_⟩
  · refine tendstoInMeasure_of_tendsto_eLpNorm hp1 ?_
    have h1 : Tendsto (fun n => (∫⁻ ω, ‖X n ω - Z ω‖ₑ ^ p ∂P) ^ (1 / p)) atTop (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp h
      rwa [ENNReal.zero_rpow_of_pos (by positivity)] at this
    refine h1.congr fun n => ?_
    rw [hE, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  · have hg := hui.memLp_of_tendstoInMeasure h
    have hL := tendsto_Lp_finite_of_tendstoInMeasure (ENNReal.one_le_ofReal.2 hp)
      ENNReal.ofReal_ne_top hX hg hui.unifIntegrable h
    have h2 := ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp hL
    rw [ENNReal.zero_rpow_of_pos hp0] at h2
    unfold pexpTendstoInMean
    simp_rw [hE]
    exact h2
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have h0 : ∀ z : ℝ, 0 ≤ min (|z - c| / ε) 1 := fun z =>
      le_min (div_nonneg (abs_nonneg _) hε.le) zero_le_one
    have h1 : ∀ z : ℝ, min (|z - c| / ε) 1 ≤ 1 := fun z => min_le_right _ _
    let g : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x => min (|x - c| / ε) 1,
        ((continuous_abs.comp (continuous_id.sub continuous_const)).div_const ε).min
          continuous_const⟩ 1 (fun x y => by
        change dist (min (|x - c| / ε) 1) (min (|y - c| / ε) 1) ≤ 1
        rw [Real.dist_eq, abs_sub_le_iff]
        constructor <;> linarith [h0 x, h0 y, h1 x, h1 y])
    have hgx : ∀ x, g x = min (|x - c| / ε) 1 := fun x => rfl
    have hconv := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hc.forall_aemeasurable hc.aemeasurable_limit).1 hc g
    have hlim0 : Tendsto (fun i => ∫ ω, g (X i ω) ∂P) atTop (𝓝 0) := by
      convert hconv using 2
      simp [hgx]
    have hint : ∀ i, Integrable (fun ω => g (X i ω)) P := fun i =>
      Integrable.of_bound (g.continuous.comp_aestronglyMeasurable (hX i)) 1
        (Eventually.of_forall fun ω => by
          change ‖g (X i ω)‖ ≤ 1
          rw [hgx, Real.norm_eq_abs, abs_of_nonneg (h0 _)]
          exact h1 _)
    have hbd : ∀ i, P {ω | ε ≤ dist (X i ω) c} ≤ ENNReal.ofReal (∫ ω, g (X i ω) ∂P) := by
      intro i
      have hm := mul_meas_ge_le_integral_of_nonneg (f := fun ω => g (X i ω))
        (Eventually.of_forall fun ω => (h0 (X i ω) : 0 ≤ g (X i ω))) (hint i) 1
      rw [one_mul] at hm
      calc P {ω | ε ≤ dist (X i ω) c} ≤ P {ω | 1 ≤ g (X i ω)} := by
            refine measure_mono fun ω hω => ?_
            have hω' : ε ≤ dist (X i ω) c := hω
            rw [Real.dist_eq] at hω'
            change 1 ≤ min (|X i ω - c| / ε) 1
            exact le_min ((one_le_div hε).2 hω') le_rfl
        _ = ENNReal.ofReal (P.real {ω | 1 ≤ g (X i ω)}) :=
            (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
        _ ≤ ENNReal.ofReal (∫ ω, g (X i ω) ∂P) := ENNReal.ofReal_le_ofReal hm
    have hlim := ENNReal.tendsto_ofReal hlim0
    rw [ENNReal.ofReal_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => by simp)
      hbd

end Modes

section Scheffe

/-- The identity `|a - b| = a + b - 2 min(a, b)`. -/
theorem pexp_abs_sub_eq (a b : ℝ) : |a - b| = a + b - 2 * min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    ring

/-- Scheffé's lemma for integrable nonnegative functions on any measure space. -/
theorem pexp_scheffe_L1 {μ : Measure Ω} {X : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hX : ∀ n, Integrable (X n) μ) (hZ : Integrable Z μ) (hX0 : ∀ n, 0 ≤ᵐ[μ] X n)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)))
    (hint : Tendsto (fun n => ∫ ω, X n ω ∂μ) atTop (𝓝 (∫ ω, Z ω ∂μ))) :
    Tendsto (fun n => ∫ ω, |X n ω - Z ω| ∂μ) atTop (𝓝 0) := by
  have hZ0 : 0 ≤ᵐ[μ] Z := by
    filter_upwards [hlim, ae_all_iff.2 hX0] with ω h1 h2
    exact ge_of_tendsto' h1 h2
  have hmeas : ∀ n, AEStronglyMeasurable (fun ω => min (X n ω) (Z ω)) μ := fun n =>
    continuous_min.comp_aestronglyMeasurable
      ((hX n).aestronglyMeasurable.prodMk hZ.aestronglyMeasurable)
  have hbd : ∀ n, ∀ᵐ ω ∂μ, ‖min (X n ω) (Z ω)‖ ≤ Z ω := fun n => by
    filter_upwards [hX0 n, hZ0] with ω h1 h2
    have h1' : 0 ≤ X n ω := h1
    have h2' : 0 ≤ Z ω := h2
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min h1' h2')]
    exact min_le_right _ _
  have hmin : ∀ n, Integrable (fun ω => min (X n ω) (Z ω)) μ := fun n =>
    hZ.mono' (hmeas n) (hbd n)
  have hD : Tendsto (fun n => ∫ ω, min (X n ω) (Z ω) ∂μ) atTop (𝓝 (∫ ω, Z ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence Z hmeas hZ hbd ?_
    filter_upwards [hlim] with ω hω
    have h := hω.min (tendsto_const_nhds : Tendsto (fun _ : ℕ => Z ω) atTop (𝓝 (Z ω)))
    rwa [min_self] at h
  have heq : ∀ n, ∫ ω, |X n ω - Z ω| ∂μ =
      ∫ ω, X n ω ∂μ + ∫ ω, Z ω ∂μ - 2 * ∫ ω, min (X n ω) (Z ω) ∂μ := by
    intro n
    have h := integral_sub (f := fun ω => X n ω + Z ω) (g := fun ω => 2 * min (X n ω) (Z ω))
      ((hX n).add hZ) ((hmin n).const_mul 2)
    rw [integral_add (hX n) hZ, integral_const_mul] at h
    rw [← h]
    exact integral_congr_ae (Eventually.of_forall fun ω => pexp_abs_sub_eq _ _)
  have hlim2 : Tendsto (fun n => ∫ ω, X n ω ∂μ + ∫ ω, Z ω ∂μ - 2 * ∫ ω, min (X n ω) (Z ω) ∂μ)
      atTop (𝓝 (∫ ω, Z ω ∂μ + ∫ ω, Z ω ∂μ - 2 * ∫ ω, Z ω ∂μ)) :=
    (hint.add tendsto_const_nhds).sub (hD.const_mul 2)
  rw [show ∫ ω, Z ω ∂μ + ∫ ω, Z ω ∂μ - 2 * ∫ ω, Z ω ∂μ = 0 by ring] at hlim2
  exact hlim2.congr fun n => (heq n).symm

/-- The total variation distance of two laws with densities `f` and `g` with respect to `μ` is
half the `L^1` distance of the densities. -/
theorem pexp_tv {μ : Measure Ω} {f g : Ω → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : ∫ ω, f ω ∂μ = ∫ ω, g ω ∂μ) :
    (⨆ A : {A : Set Ω // MeasurableSet A}, |∫ ω in A, f ω ∂μ - ∫ ω in A, g ω ∂μ|) =
      1 / 2 * ∫ ω, |f ω - g ω| ∂μ := by
  have hh : Integrable (fun ω => f ω - g ω) μ := hf.sub hg
  have ha : Integrable (fun ω => |f ω - g ω|) μ := hh.abs
  have h0 : ∫ ω, (f ω - g ω) ∂μ = 0 := by rw [integral_sub hf hg, hfg, sub_self]
  have hA : ∀ A : Set Ω,
      ∫ ω in A, f ω ∂μ - ∫ ω in A, g ω ∂μ = ∫ ω in A, (f ω - g ω) ∂μ := fun _ =>
    (integral_sub hf.integrableOn hg.integrableOn).symm
  have hpi : Integrable (fun ω => (f ω - g ω + |f ω - g ω|) / 2) μ := (hh.add ha).div_const 2
  have hqi : Integrable (fun ω => (|f ω - g ω| - (f ω - g ω)) / 2) μ := (ha.sub hh).div_const 2
  have hp : ∫ ω, (f ω - g ω + |f ω - g ω|) / 2 ∂μ = 1 / 2 * ∫ ω, |f ω - g ω| ∂μ := by
    rw [integral_div, integral_add hh ha, h0]
    ring
  have hq : ∫ ω, (|f ω - g ω| - (f ω - g ω)) / 2 ∂μ = 1 / 2 * ∫ ω, |f ω - g ω| ∂μ := by
    rw [integral_div, integral_sub ha hh, h0]
    ring
  have hle : ∀ A : Set Ω, |∫ ω in A, (f ω - g ω) ∂μ| ≤ 1 / 2 * ∫ ω, |f ω - g ω| ∂μ := by
    intro A
    rw [abs_le]
    constructor
    · rw [← hq, neg_le]
      calc -∫ ω in A, (f ω - g ω) ∂μ = ∫ ω in A, -(f ω - g ω) ∂μ := (integral_neg _).symm
        _ ≤ ∫ ω in A, (|f ω - g ω| - (f ω - g ω)) / 2 ∂μ := by
            refine setIntegral_mono hh.neg.integrableOn hqi.integrableOn fun ω => ?_
            change -(f ω - g ω) ≤ (|f ω - g ω| - (f ω - g ω)) / 2
            linarith [neg_le_abs (f ω - g ω)]
        _ ≤ ∫ ω, (|f ω - g ω| - (f ω - g ω)) / 2 ∂μ := by
            refine setIntegral_le_integral hqi (Eventually.of_forall fun ω => ?_)
            change (0 : ℝ) ≤ (|f ω - g ω| - (f ω - g ω)) / 2
            linarith [le_abs_self (f ω - g ω)]
    · rw [← hp]
      calc ∫ ω in A, (f ω - g ω) ∂μ ≤ ∫ ω in A, (f ω - g ω + |f ω - g ω|) / 2 ∂μ := by
            refine setIntegral_mono hh.integrableOn hpi.integrableOn fun ω => ?_
            change f ω - g ω ≤ (f ω - g ω + |f ω - g ω|) / 2
            linarith [le_abs_self (f ω - g ω)]
        _ ≤ ∫ ω, (f ω - g ω + |f ω - g ω|) / 2 ∂μ := by
            refine setIntegral_le_integral hpi (Eventually.of_forall fun ω => ?_)
            change (0 : ℝ) ≤ (f ω - g ω + |f ω - g ω|) / 2
            linarith [neg_le_abs (f ω - g ω)]
  have hA0 : MeasurableSet {ω | 0 ≤ f ω - g ω} := measurableSet_le measurable_const (hfm.sub hgm)
  have hatt : ∫ ω in {ω | 0 ≤ f ω - g ω}, (f ω - g ω) ∂μ = 1 / 2 * ∫ ω, |f ω - g ω| ∂μ := by
    rw [← hp, ← integral_indicator hA0]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Set.indicator_apply]
    split_ifs with hω
    · have hω' : 0 ≤ f ω - g ω := hω
      rw [abs_of_nonneg hω']
      ring
    · have hω' : ¬ (0 ≤ f ω - g ω) := hω
      rw [abs_of_neg (not_le.1 hω')]
      ring
  have hbdd : BddAbove (Set.range fun A : {A : Set Ω // MeasurableSet A} =>
      |∫ ω in A, f ω ∂μ - ∫ ω in A, g ω ∂μ|) := by
    refine ⟨1 / 2 * ∫ ω, |f ω - g ω| ∂μ, ?_⟩
    rintro _ ⟨A, rfl⟩
    dsimp only
    rw [hA]
    exact hle _
  have : Nonempty {A : Set Ω // MeasurableSet A} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  refine le_antisymm (ciSup_le fun A => ?_) (le_ciSup_of_le hbdd ⟨_, hA0⟩ ?_)
  · rw [hA]
    exact hle _
  · change 1 / 2 * ∫ ω, |f ω - g ω| ∂μ ≤
      |∫ ω in {ω | 0 ≤ f ω - g ω}, f ω ∂μ - ∫ ω in {ω | 0 ≤ f ω - g ω}, g ω ∂μ|
    rw [hA, hatt]
    exact le_abs_self _

/-- **Proposition (Scheffé's lemma).** 1. Let `X_n ≥ 0` with `X_n → X` almost surely and
`E[X_n] → E[X] < ∞`. Then `E|X_n - X| → 0`.

In Lean: the limit `X` is `Z`, the means of the nonnegative variables are lower Lebesgue integrals
of `ENNReal.ofReal`, and the conclusion is convergence in mean of order `1`,
`pexpTendstoInMean P 1 X Z`. Part 2 is `pexp_scheffe_densities`. -/
@[book "prop:pexp-scheffe"]
theorem pexp_scheffe {X : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hXm : ∀ n, AEStronglyMeasurable (X n) P)
    (hZm : AEStronglyMeasurable Z P) (hX0 : ∀ n, 0 ≤ᵐ[P] X n)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)))
    (hZfin : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P < ∞)
    (hE : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P))) :
    pexpTendstoInMean P 1 X Z := by
  have hZ0 : 0 ≤ᵐ[P] Z := by
    filter_upwards [hlim, ae_all_iff.2 hX0] with ω h1 h2
    exact ge_of_tendsto' h1 h2
  have hZ : Integrable Z P := ⟨hZm, (hasFiniteIntegral_iff_ofReal hZ0).2 hZfin⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hE.eventually (eventually_lt_nhds hZfin))
  have hXi : ∀ k, Integrable (X (k + N)) P := fun k =>
    ⟨hXm _, (hasFiniteIntegral_iff_ofReal (hX0 _)).2 (hN _ (Nat.le_add_left N k))⟩
  have hint : Tendsto (fun k => ∫ ω, X (k + N) ω ∂P) atTop (𝓝 (∫ ω, Z ω ∂P)) := by
    rw [integral_eq_lintegral_of_nonneg_ae hZ0 hZm]
    refine ((ENNReal.tendsto_toReal hZfin.ne).comp
      ((tendsto_add_atTop_iff_nat N).2 hE)).congr fun k => ?_
    exact (integral_eq_lintegral_of_nonneg_ae (hX0 _) (hXm _)).symm
  have h1 := pexp_scheffe_L1 hXi hZ (fun _ => hX0 _)
    (hlim.mono fun ω hω => hω.comp (tendsto_add_atTop_nat N)) hint
  have h2 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_zero] at h2
  unfold pexpTendstoInMean
  refine (tendsto_add_atTop_iff_nat N).1 (h2.congr fun k => ?_)
  simp only [ENNReal.rpow_one]
  exact ofReal_integral_norm_eq_lintegral_eNorm ((hXi k).sub hZ)

/-- **Proposition (Scheffé's lemma).** 2. Let `μ` be a measure on a space `S`, and let `f_n`
and `f` be probability densities with respect to `μ` with `f_n → f` `μ`-almost everywhere. Then
`∫ |f_n - f| dμ → 0`, and the laws `P_n = f_n μ` and `P = f μ` satisfy
`sup_A |P_n(A) - P(A)| = ½ ∫ |f_n - f| dμ → 0`.

In Lean: the density `f` is `g`. A probability density is a measurable nonnegative function
with integral `1`, and `P_n(A)` is the integral of `f_n` over `A`; the supremum runs over the
measurable sets `A`. Part 1 is `pexp_scheffe`. -/
@[book "prop:pexp-scheffe"]
theorem pexp_scheffe_densities {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hfm : ∀ n, Measurable (f n)) (hgm : Measurable g) (hf0 : ∀ n ω, 0 ≤ f n ω)
    (hf1 : ∀ n, ∫ ω, f n ω ∂μ = 1) (hg1 : ∫ ω, g ω ∂μ = 1)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => ∫ ω, |f n ω - g ω| ∂μ) atTop (𝓝 0) ∧
    (∀ n, (⨆ A : {A : Set Ω // MeasurableSet A}, |∫ ω in A, f n ω ∂μ - ∫ ω in A, g ω ∂μ|) =
      1 / 2 * ∫ ω, |f n ω - g ω| ∂μ) ∧
    Tendsto (fun n => ⨆ A : {A : Set Ω // MeasurableSet A},
      |∫ ω in A, f n ω ∂μ - ∫ ω in A, g ω ∂μ|) atTop (𝓝 0) := by
  have hfi : ∀ n, Integrable (f n) μ := fun n => by
    by_contra h
    have h' := hf1 n
    rw [integral_undef h] at h'
    exact zero_ne_one h'
  have hgi : Integrable g μ := by
    by_contra h
    rw [integral_undef h] at hg1
    exact zero_ne_one hg1
  have hL1 := pexp_scheffe_L1 hfi hgi (fun n => Eventually.of_forall (hf0 n)) hlim
    (by simp_rw [hf1, hg1]; exact tendsto_const_nhds)
  have htv := fun n => pexp_tv (hfm n) hgm (hfi n) hgi ((hf1 n).trans hg1.symm)
  refine ⟨hL1, htv, ?_⟩
  simp_rw [htv]
  have h := hL1.const_mul (1 / 2)
  rwa [mul_zero] at h

end Scheffe

section Escape

/-- The split `x^+ = (min(x, K))^+ + (x - K)^+` for `K ≥ 0`. -/
theorem pexp_ofReal_split (x : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ENNReal.ofReal x = ENNReal.ofReal (min x K) + ENNReal.ofReal (x - K) := by
  rcases le_total x K with h | h
  · rw [min_eq_left h, ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), add_zero]
  · rw [min_eq_right h, ← ENNReal.ofReal_add hK (sub_nonneg.2 h)]
    congr 1
    ring

/-- The upper limit of `u_n + v_n` when `v_n` tends to a finite limit `a`. -/
theorem pexp_limsup_add_tendsto {u v : ℕ → ℝ≥0∞} {a : ℝ≥0∞} (ha : a ≠ ∞)
    (hv : Tendsto v atTop (𝓝 a)) :
    limsup (fun n => u n + v n) atTop = limsup u atTop + a := by
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hev : ∀ᶠ n in atTop, u n + v n ≤ u n + (a + ε) := by
      filter_upwards [(ENNReal.tendsto_nhds ha).1 hv ε (ENNReal.coe_pos.2 hε)] with n hn
      gcongr
      exact hn.2
    calc limsup (fun n => u n + v n) atTop ≤ limsup (fun n => u n + (a + ε)) atTop :=
          limsup_le_limsup hev
      _ = limsup u atTop + (a + ε) :=
          limsup_add_const atTop u _ (by isBoundedDefault) (by isBoundedDefault)
      _ = limsup u atTop + a + ε := (add_assoc _ _ _).symm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hev : ∀ᶠ n in atTop, u n + a ≤ u n + v n + ε := by
      filter_upwards [(ENNReal.tendsto_nhds ha).1 hv ε (ENNReal.coe_pos.2 hε)] with n hn
      rw [add_assoc]
      gcongr
      exact tsub_le_iff_right.1 hn.1
    calc limsup u atTop + a = limsup (fun n => u n + a) atTop :=
          (limsup_add_const atTop u a (by isBoundedDefault) (by isBoundedDefault)).symm
      _ ≤ limsup (fun n => u n + v n + ε) atTop := limsup_le_limsup hev
      _ = limsup (fun n => u n + v n) atTop + ε :=
          limsup_add_const atTop (fun n => u n + v n) _ (by isBoundedDefault)
            (by isBoundedDefault)

/-- **Proposition (the mass that escapes).** Let `X_n ≥ 0` and `X_n → X` almost surely, with
`E[X] < ∞`. Then `limsup_n E[X_n] - E[X] = lim_{K → ∞} limsup_n E[(X_n - K)^+]` in `[0, ∞]`, and
the limit in `K` exists because the expression is nonincreasing in `K`. In particular
`E[X_n] → E[X]` if and only if the right side is `0`.

In Lean: the limit `X` is `Z`, on a finite measure space. The means are lower Lebesgue integrals
of `ENNReal.ofReal`, so `(X_n - K)^+` enters as `ENNReal.ofReal (X_n - K)`; in this form the
hypothesis `X_n ≥ 0` is not needed. The function of `K`
is antitone, and its limit is its infimum over `K`. Since `E[X] < ∞`, the difference is stated
as `limsup_n E[X_n] = E[X] + lim_K limsup_n E[(X_n - K)^+]`. -/
@[book "prop:pexp-escape"]
theorem pexp_escape [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hXm : ∀ n, Measurable (X n)) (hZm : Measurable Z)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)))
    (hZ : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P < ∞) :
    Antitone (fun K : ℝ => limsup (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω - K) ∂P) atTop) ∧
    Tendsto (fun K : ℝ => limsup (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω - K) ∂P) atTop) atTop
      (𝓝 (⨅ K : ℝ, limsup (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω - K) ∂P) atTop)) ∧
    limsup (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω) ∂P) atTop =
      ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P +
        ⨅ K : ℝ, limsup (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω - K) ∂P) atTop ∧
    (Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω) ∂P) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P)) ↔
      ⨅ K : ℝ, limsup (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω - K) ∂P) atTop = 0) := by
  set L : ℝ → ℝ≥0∞ := fun K => limsup (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω - K) ∂P) atTop
    with hL
  set E := ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P with hE
  have hanti : Antitone L := fun K K' hKK' =>
    limsup_le_limsup (Eventually.of_forall fun n =>
      lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (by linarith))
  have hsplit : ∀ K, 0 ≤ K → ∀ n, ∫⁻ ω, ENNReal.ofReal (X n ω) ∂P =
      ∫⁻ ω, ENNReal.ofReal (X n ω - K) ∂P + ∫⁻ ω, ENNReal.ofReal (min (X n ω) K) ∂P := by
    intro K hK n
    rw [add_comm, ← lintegral_add_left
      ((hXm n).min (measurable_const : Measurable fun _ : Ω => K)).ennreal_ofReal]
    exact lintegral_congr fun ω => pexp_ofReal_split (X n ω) hK
  have hconv : ∀ K : ℝ, Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (min (X n ω) K) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (min (Z ω) K) ∂P)) := by
    intro K
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal K)
      (fun n => ((hXm n).min (measurable_const : Measurable fun _ : Ω => K)).ennreal_ofReal)
      (fun n => Eventually.of_forall fun ω => ENNReal.ofReal_le_ofReal (min_le_right _ _))
      (by
        rw [lintegral_const]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)) ?_
    filter_upwards [hlim] with ω hω
    exact ENNReal.tendsto_ofReal
      (hω.min (tendsto_const_nhds : Tendsto (fun _ : ℕ => K) atTop (𝓝 K)))
  have hminE : ∀ K : ℝ, ∫⁻ ω, ENNReal.ofReal (min (Z ω) K) ∂P ≤ E := fun K =>
    lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hdec : ∀ K : ℝ, 0 ≤ K → limsup (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω) ∂P) atTop =
      L K + ∫⁻ ω, ENNReal.ofReal (min (Z ω) K) ∂P := by
    intro K hK
    simp_rw [hsplit K hK]
    exact pexp_limsup_add_tendsto ((hminE K).trans_lt hZ).ne (hconv K)
  have hsup : E = ⨆ k : ℕ, ∫⁻ ω, ENNReal.ofReal (min (Z ω) k) ∂P := by
    rw [hE, ← lintegral_iSup (f := fun (k : ℕ) ω => ENNReal.ofReal (min (Z ω) k))
      (fun k => (hZm.min measurable_const).ennreal_ofReal) ?_]
    · congr 1
      funext ω
      refine le_antisymm ?_ (iSup_le fun k => ENNReal.ofReal_le_ofReal (min_le_left _ _))
      obtain ⟨k, hk⟩ := exists_nat_ge (Z ω)
      exact le_iSup_of_le k (le_of_eq (by rw [min_eq_left hk]))
    · intro j k hjk ω
      exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.2 hjk))
  have hmain : limsup (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω) ∂P) atTop = E + ⨅ K, L K := by
    apply le_antisymm
    · rw [ENNReal.add_iInf]
      refine le_iInf fun K => ?_
      rcases le_total 0 K with hK | hK
      · rw [hdec K hK, add_comm (L K)]
        exact add_le_add (hminE K) le_rfl
      · rw [hdec 0 le_rfl, add_comm (L 0)]
        exact add_le_add (hminE 0) (hanti hK)
    · rw [hsup, ENNReal.iSup_add]
      refine iSup_le fun k => ?_
      rw [hdec k (Nat.cast_nonneg k), add_comm (L k)]
      exact add_le_add le_rfl (iInf_le _ _)
  refine ⟨hanti, tendsto_atTop_iInf hanti, hmain, fun h => ?_, fun h => ?_⟩
  · rw [h.limsup_eq] at hmain
    have h0 : E + 0 = E + ⨅ K, L K := by rw [add_zero]; exact hmain
    exact ((ENNReal.add_right_inj hZ.ne).1 h0).symm
  · rw [h, add_zero] at hmain
    refine tendsto_of_le_liminf_of_limsup_le ?_ hmain.le
    calc E = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (X n ω)) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with ω hω
          exact (ENNReal.tendsto_ofReal hω).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω) ∂P) atTop :=
          lintegral_liminf_le' fun n => (hXm n).ennreal_ofReal.aemeasurable

end Escape

section Metric

/-- The distance `d(X, Y) = E[min(|X - Y|, 1)]` of two random variables. -/
noncomputable def pexpDist (P : Measure Ω) (X Y : Ω → ℝ) : ℝ := ∫ ω, min |X ω - Y ω| 1 ∂P

/-- The variable `min(|X - Y|, 1)` is integrable on a finite measure space. -/
theorem pexpDist_integrable [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : AEStronglyMeasurable X P)
    (hY : AEStronglyMeasurable Y P) : Integrable (fun ω => min |X ω - Y ω| 1) P := by
  refine Integrable.of_bound (f := fun ω => min |X ω - Y ω| 1)
    ((continuous_abs.min continuous_const).comp_aestronglyMeasurable (hX.sub hY)) 1
    (Eventually.of_forall fun ω => ?_)
  change ‖min |X ω - Y ω| 1‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
  exact min_le_right _ _

/-- The triangle inequality for `min(|a - b|, 1)`. -/
theorem pexp_min_abs_triangle (a b c : ℝ) : min |a - c| 1 ≤ min |a - b| 1 + min |b - c| 1 := by
  have h := abs_sub_le a b c
  have h1 : 0 ≤ min |a - b| 1 := le_min (abs_nonneg _) zero_le_one
  have h2 : 0 ≤ min |b - c| 1 := le_min (abs_nonneg _) zero_le_one
  rcases min_cases |a - b| 1 with ⟨hab, -⟩ | ⟨hab, -⟩ <;>
  rcases min_cases |b - c| 1 with ⟨hbc, -⟩ | ⟨hbc, -⟩ <;>
  linarith [min_le_left |a - c| 1, min_le_right |a - c| 1]

/-- **Proposition (a distance for convergence in probability).** For random variables `X` and `Y`
put `d(X, Y) = E[min(|X - Y|, 1)]`. Then `d` is a distance on the random variables, if we
identify variables that are equal almost surely, and `X_n → X` in probability if and only if
`d(X_n, X) → 0`.

In Lean: `d` is `pexpDist P`. The distance clauses are: `d ≥ 0`, `d` is symmetric, the triangle
inequality, `d` depends only on the classes of almost sure equality, and `d(X, Y) = 0` exactly
when `X = Y` almost surely. Convergence in probability is Mathlib's `TendstoInMeasure`, and the
limit `X` is `Z`. -/
@[book "prop:pexp-metric-probability"]
theorem pexp_metric_probability [IsProbabilityMeasure P] :
    (∀ X Y : Ω → ℝ, 0 ≤ pexpDist P X Y) ∧
    (∀ X Y : Ω → ℝ, pexpDist P X Y = pexpDist P Y X) ∧
    (∀ X Y Z : Ω → ℝ, AEStronglyMeasurable X P → AEStronglyMeasurable Y P →
      AEStronglyMeasurable Z P → pexpDist P X Z ≤ pexpDist P X Y + pexpDist P Y Z) ∧
    (∀ X X' Y Y' : Ω → ℝ, X =ᵐ[P] X' → Y =ᵐ[P] Y' → pexpDist P X Y = pexpDist P X' Y') ∧
    (∀ X Y : Ω → ℝ, AEStronglyMeasurable X P → AEStronglyMeasurable Y P →
      (pexpDist P X Y = 0 ↔ X =ᵐ[P] Y)) ∧
    (∀ (X : ℕ → Ω → ℝ) (Z : Ω → ℝ), (∀ n, Measurable (X n)) → Measurable Z →
      (TendstoInMeasure P X atTop Z ↔ Tendsto (fun n => pexpDist P (X n) Z) atTop (𝓝 0))) := by
  have hnn : ∀ (X Y : Ω → ℝ) ω, 0 ≤ min |X ω - Y ω| 1 := fun _ _ _ =>
    le_min (abs_nonneg _) zero_le_one
  refine ⟨fun X Y => integral_nonneg (hnn X Y), fun X Y => ?_, fun X Y Z hX hY hZ => ?_,
    fun X X' Y Y' hX hY => ?_, fun X Y hX hY => ?_, fun X Z hX hZ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · unfold pexpDist
    congr 1
    funext ω
    rw [abs_sub_comm]
  · unfold pexpDist
    rw [← integral_add (pexpDist_integrable hX hY) (pexpDist_integrable hY hZ)]
    exact integral_mono (pexpDist_integrable hX hZ)
      ((pexpDist_integrable hX hY).add (pexpDist_integrable hY hZ))
      fun ω => pexp_min_abs_triangle (X ω) (Y ω) (Z ω)
  · unfold pexpDist
    refine integral_congr_ae ?_
    filter_upwards [hX, hY] with ω h1 h2
    rw [h1, h2]
  · unfold pexpDist
    rw [integral_eq_zero_iff_of_nonneg_ae (f := fun ω => min |X ω - Y ω| 1)
      (Eventually.of_forall (hnn X Y)) (pexpDist_integrable hX hY)]
    constructor
    · intro h
      filter_upwards [h] with ω hω
      have hω' : min |X ω - Y ω| 1 = 0 := hω
      rcases min_cases |X ω - Y ω| 1 with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1] at hω'
        exact sub_eq_zero.1 (abs_eq_zero.1 hω')
      · rw [h1] at hω'
        exact absurd hω' one_ne_zero
    · intro h
      filter_upwards [h] with ω hω
      change min |X ω - Y ω| 1 = 0
      rw [hω, sub_self, abs_zero, min_eq_left zero_le_one]
  · rw [tendstoInMeasure_iff_dist] at h
    rw [Metric.tendsto_atTop]
    intro a ha
    have hS : ∀ n, MeasurableSet {ω | a / 2 ≤ dist (X n ω) (Z ω)} := fun n =>
      measurableSet_le measurable_const ((hX n).dist hZ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 (h (a / 2) (half_pos ha))).2 _
      (ENNReal.ofReal_pos.2 (half_pos ha)))
    refine ⟨N, fun n hn => ?_⟩
    have hP : P.real {ω | a / 2 ≤ dist (X n ω) (Z ω)} < a / 2 :=
      ENNReal.toReal_lt_of_lt_ofReal (hN n hn)
    have hd0 : 0 ≤ pexpDist P (X n) Z := integral_nonneg (hnn (X n) Z)
    have hi : Integrable ({ω | a / 2 ≤ dist (X n ω) (Z ω)}.indicator fun _ => (1 : ℝ)) P :=
      (integrable_const 1).indicator (hS n)
    have hle : pexpDist P (X n) Z ≤ a / 2 + P.real {ω | a / 2 ≤ dist (X n ω) (Z ω)} := by
      calc pexpDist P (X n) Z ≤ ∫ ω, (a / 2 +
            {ω | a / 2 ≤ dist (X n ω) (Z ω)}.indicator (fun _ => (1 : ℝ)) ω) ∂P := by
            refine integral_mono (pexpDist_integrable (hX n).aestronglyMeasurable
              hZ.aestronglyMeasurable) ((integrable_const _).add hi) fun ω => ?_
            change min |X n ω - Z ω| 1 ≤
              a / 2 + {ω | a / 2 ≤ dist (X n ω) (Z ω)}.indicator (fun _ => (1 : ℝ)) ω
            by_cases hω : a / 2 ≤ dist (X n ω) (Z ω)
            · rw [Set.indicator_of_mem (show ω ∈ {ω | a / 2 ≤ dist (X n ω) (Z ω)} from hω)]
              linarith [min_le_right |X n ω - Z ω| 1]
            · rw [Set.indicator_of_notMem
                (show ω ∉ {ω | a / 2 ≤ dist (X n ω) (Z ω)} from hω)]
              rw [Real.dist_eq] at hω
              linarith [min_le_left |X n ω - Z ω| 1, not_le.1 hω]
        _ = a / 2 + P.real {ω | a / 2 ≤ dist (X n ω) (Z ω)} := by
            rw [integral_add (integrable_const _) hi, integral_const,
              integral_indicator_const _ (hS n)]
            simp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hd0]
    linarith
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have he0 : 0 < min ε 1 := lt_min hε one_pos
    have hbd : ∀ n, P {ω | ε ≤ dist (X n ω) (Z ω)} ≤
        ENNReal.ofReal (pexpDist P (X n) Z / min ε 1) := by
      intro n
      have hm := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => min |X n ω - Z ω| 1)
        (Eventually.of_forall (hnn (X n) Z))
        (pexpDist_integrable (hX n).aestronglyMeasurable hZ.aestronglyMeasurable) (min ε 1)
      calc P {ω | ε ≤ dist (X n ω) (Z ω)} ≤ P {ω | min ε 1 ≤ min |X n ω - Z ω| 1} := by
            refine measure_mono fun ω hω => ?_
            have hω' : ε ≤ dist (X n ω) (Z ω) := hω
            rw [Real.dist_eq] at hω'
            exact min_le_min hω' le_rfl
        _ = ENNReal.ofReal (P.real {ω | min ε 1 ≤ min |X n ω - Z ω| 1}) :=
            (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
        _ ≤ ENNReal.ofReal (pexpDist P (X n) Z / min ε 1) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [le_div_iff₀' he0]
            exact hm
    have hlim : Tendsto (fun n => ENNReal.ofReal (pexpDist P (X n) Z / min ε 1)) atTop
        (𝓝 0) := by
      have h2 := ENNReal.tendsto_ofReal (h.div_const (min ε 1))
      rwa [zero_div, ENNReal.ofReal_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => by simp)
      hbd

end Metric

section ChangeMeasure

/-- **Definition (change of probability).** Let `Z ≥ 0` be a random variable on `(Ω, F, P)`
with `E[Z] = 1`. The probability `Q` with the density `Z` is `Q(A) = E[Z 1_A]` for `A ∈ F`. We
write `Z = dQ/dP`, and `E_Q` for the expectation under `Q`. The passage from `P` to `Q` is a
change of probability.

In Lean: Mathlib's `P.withDensity` of `ENNReal.ofReal ∘ Z`. The formula for `Q(A)` is
`pexpChangeMeasure_apply`, and `Q` is a probability when `Z ≥ 0` and `E[Z] = 1`, by
`pexpChangeMeasure_isProbabilityMeasure`. -/
@[book "def:pexp-change-measure"]
noncomputable def pexpChangeMeasure (P : Measure Ω) (Z : Ω → ℝ) : Measure Ω :=
  P.withDensity fun ω => ENNReal.ofReal (Z ω)

theorem pexpChangeMeasure_apply (P : Measure Ω) (Z : Ω → ℝ) {A : Set Ω} (hA : MeasurableSet A) :
    pexpChangeMeasure P Z A = ∫⁻ ω in A, ENNReal.ofReal (Z ω) ∂P :=
  withDensity_apply _ hA

theorem pexpChangeMeasure_isProbabilityMeasure {Z : Ω → ℝ} (hZ : ∀ ω, 0 ≤ Z ω)
    (h1 : ∫ ω, Z ω ∂P = 1) : IsProbabilityMeasure (pexpChangeMeasure P Z) := by
  have hint : Integrable Z P := by
    by_contra h
    rw [integral_undef h] at h1
    exact zero_ne_one h1
  refine ⟨?_⟩
  rw [pexpChangeMeasure_apply P Z MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hZ), h1, ENNReal.ofReal_one]

/-- **Proposition (means under a change of probability).** Let `Q` have the density `Z` with
respect to `P`. 1. For each random variable `Y ≥ 0`, `E_Q[Y] = E[YZ]`. A random variable `Y` is
`Q`-integrable if and only if `YZ` is `P`-integrable, and then the same formula holds. 2. If
`Z > 0` almost surely, then `P` has the density `1/Z` with respect to `Q`. 3. If `X` is a random
variable, its law under `Q` is `μ_X^Q(B) = E[Z 1{X ∈ B}]`. If `Z = h(X)` for a measurable
`h ≥ 0`, then `μ_X^Q` has the density `h` with respect to the law `μ_X` of `X` under `P`.

In Lean: `Z` is measurable and nonnegative, and the means of nonnegative variables are lower
Lebesgue integrals. The formula for the mean of a `Q`-integrable `Y` holds without the
integrability, since both sides are `0` without it. -/
@[book "prop:pexp-change-law"]
theorem pexp_change_law {Z : Ω → ℝ} (hZm : Measurable Z) (hZ : ∀ ω, 0 ≤ Z ω) :
    ((∀ Y : Ω → ℝ, Measurable Y → (∀ ω, 0 ≤ Y ω) →
        ∫⁻ ω, ENNReal.ofReal (Y ω) ∂(pexpChangeMeasure P Z) =
          ∫⁻ ω, ENNReal.ofReal (Y ω * Z ω) ∂P) ∧
      (∀ Y : Ω → ℝ, Integrable Y (pexpChangeMeasure P Z) ↔
        Integrable (fun ω => Y ω * Z ω) P) ∧
      (∀ Y : Ω → ℝ, ∫ ω, Y ω ∂(pexpChangeMeasure P Z) = ∫ ω, Y ω * Z ω ∂P)) ∧
    ((∀ᵐ ω ∂P, 0 < Z ω) → pexpChangeMeasure (pexpChangeMeasure P Z) (fun ω => (Z ω)⁻¹) = P) ∧
    (∀ {E : Type u} [MeasurableSpace E] (X : Ω → E), Measurable X →
      (∀ B, MeasurableSet B →
        (pexpChangeMeasure P Z).map X B = ∫⁻ ω in X ⁻¹' B, ENNReal.ofReal (Z ω) ∂P) ∧
      ∀ h : E → ℝ, Measurable h → Z = h ∘ X →
        (pexpChangeMeasure P Z).map X = pexpChangeMeasure (P.map X) h) := by
  have hf : Measurable fun ω => ENNReal.ofReal (Z ω) := hZm.ennreal_ofReal
  have hlt : ∀ᵐ ω ∂P, ENNReal.ofReal (Z ω) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have htoReal : ∀ ω, (ENNReal.ofReal (Z ω)).toReal = Z ω := fun ω => ENNReal.toReal_ofReal (hZ ω)
  refine ⟨⟨fun Y hY hY0 => ?_, fun Y => ?_, fun Y => ?_⟩, fun hpos => ?_,
    fun X hX => ⟨fun B hB => ?_, fun h hh hZh => ?_⟩⟩
  · rw [pexpChangeMeasure, lintegral_withDensity_eq_lintegral_mul _ hf hY.ennreal_ofReal]
    refine lintegral_congr fun ω => ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (hY0 ω), mul_comm]
  · rw [pexpChangeMeasure, integrable_withDensity_iff_integrable_smul' hf hlt]
    simp only [htoReal, smul_eq_mul, mul_comm (Z _)]
  · rw [pexpChangeMeasure, integral_withDensity_eq_integral_toReal_smul hf hlt]
    simp only [htoReal, smul_eq_mul, mul_comm (Z _)]
  · have hinv : (fun ω => ENNReal.ofReal (Z ω)⁻¹) =ᵐ[P] fun ω => (ENNReal.ofReal (Z ω))⁻¹ := by
      filter_upwards [hpos] with ω hω
      exact ENNReal.ofReal_inv_of_pos hω
    rw [pexpChangeMeasure, pexpChangeMeasure]
    rw [withDensity_congr_ae (μ := P.withDensity fun ω => ENNReal.ofReal (Z ω))
      ((withDensity_absolutelyContinuous P _).ae_le hinv)]
    refine withDensity_inv_same hf ?_ (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
    filter_upwards [hpos] with ω hω
    exact (ENNReal.ofReal_pos.2 hω).ne'
  · rw [Measure.map_apply hX hB, pexpChangeMeasure_apply _ _ (hX hB)]
  · ext B hB
    rw [Measure.map_apply hX hB, pexpChangeMeasure_apply _ _ (hX hB),
      pexpChangeMeasure_apply _ _ hB, setLIntegral_map hB hh.ennreal_ofReal hX, hZh]
    rfl

end ChangeMeasure

end Math3.P3
