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
import Math3.Core

/-!
# P3 Chapter 2: Expectation as an integral

This module states and proves results of Chapter 2 of the volume P3.

* The change of variables formula for the law of a random element.
* Lyapunov's inequality.
* Uniform integrability as a limit of tail means, its two other forms, and sufficient conditions.
* Vitali's convergence theorem, by Mathlib's `tendsto_Lp_finite_of_tendstoInMeasure`.
* Convergence in mean, and almost sure convergence along a subsequence.
* The change of probability by a density, and the means and laws under it.

Not stated here: Wald's identity for nonnegative terms, the formula for the mass that escapes,
de la Vallée Poussin's criterion, Scheffé's lemma, the counterexamples between the modes of
convergence, the distance for convergence in probability, and the two algorithms.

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

end UniformIntegrability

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

end Modes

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
