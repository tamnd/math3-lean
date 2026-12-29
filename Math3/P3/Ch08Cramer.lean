/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Probability.IdentDistrib
import Mathlib.Topology.Order.Compact
import Math3.P3.Ch08RateFunctions

/-!
# P3 Chapter 8: Cramér's theorem

This module states and proves results of Chapter 8 of the volume P3.

* Cramér's upper bound.
* The tilted law, its mean, and the change of probability for a sample.
* The large deviation principle, and Cramér's theorem.
* The error of the estimate with the tilted law.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Upper

theorem ldev_le_exp_neg_iff {p : ℝ≥0∞} {n : ℕ} (hn : 1 ≤ n) {r : EReal} :
    p ≤ EReal.exp (-((n : EReal) * r)) ↔ r ≤ -ENNReal.log p / (n : EReal) := by
  have h0 : (0 : EReal) < (n : EReal) := by exact_mod_cast hn
  have h1 : (n : EReal) ≠ ⊤ := EReal.natCast_ne_top n
  rw [EReal.le_div_iff_mul_le h0 h1, EReal.le_neg, mul_comm r]
  conv_lhs => rw [← ENNReal.exp_log p]
  exact EReal.exp_le_exp_iff

theorem ldev_mem_of_ident {X Y : Ω → ℝ} (h : IdentDistrib X Y P P) :
    integrableExpSet X P = integrableExpSet Y P := by
  ext θ
  exact (h.comp (u := fun y => Real.exp (θ * y)) (by fun_prop)).integrable_iff

theorem ldev_cgf_of_ident {X Y : Ω → ℝ} (h : IdentDistrib X Y P P) : cgf X P = cgf Y P := by
  funext θ
  exact congrArg Real.log (h.comp (u := fun y => Real.exp (θ * y)) (by fun_prop)).integral_eq

variable {X : ℕ → Ω → ℝ}

theorem ldev_integrable_sum [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ integrableExpSet (X 0) P) :
    Integrable (fun ω => Real.exp (θ * (∑ i ∈ Finset.range n, X i) ω)) P :=
  hind.integrable_exp_mul_sum hX fun i _ => by
    rw [← ldev_mem_of_ident (hid i)] at hθ
    exact hθ

theorem ldev_cgf_sum [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ integrableExpSet (X 0) P) :
    cgf (∑ i ∈ Finset.range n, X i) P θ = n * cgf (X 0) P θ := by
  rw [hind.cgf_sum hX fun i _ => by
    rw [← ldev_mem_of_ident (hid i)] at hθ
    exact hθ]
  simp [fun i => ldev_cgf_of_ident (hid i)]

/-- `P(S_n ≥ nx) ≤ e^{-nI(x)}` for `x ≥ m`. -/
theorem ldev_upper_ge [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hi : Integrable (X 0) P) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : ∫ ω, X 0 ω ∂P ≤ x) :
    P {ω | n * x ≤ ∑ i ∈ Finset.range n, X i ω} ≤
      EReal.exp (-((n : EReal) * ldevRate (X 0) P x)) := by
  rw [ldev_le_exp_neg_iff hn, ldevRate_eq_iSup_nonneg hi hx]
  refine iSup_le fun θ => iSup_le fun h0 => ?_
  by_cases hθ : θ ∈ integrableExpSet (X 0) P
  · rw [ldev_term_of_mem hθ, ← ldev_le_exp_neg_iff hn]
    have h1 := measure_ge_le_exp_cgf (n * x) h0 (ldev_integrable_sum hX hind hid n hθ)
    rw [ldev_cgf_sum hX hind hid n hθ] at h1
    simp only [Finset.sum_apply] at h1
    have h2 : (-((n : EReal) * ((θ * x - cgf (X 0) P θ : ℝ) : EReal))) =
        ((-θ * (n * x) + n * cgf (X 0) P θ : ℝ) : EReal) := by
      rw [← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_neg]
      congr 1
      ring
    rw [h2, EReal.exp_coe, ← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h1
  · rw [ldev_term_of_notMem (hX 0).aemeasurable hθ]
    exact bot_le

/-- `P(S_n ≤ nx) ≤ e^{-nI(x)}` for `x ≤ m`. -/
theorem ldev_upper_le [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hi : Integrable (X 0) P) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≤ ∫ ω, X 0 ω ∂P) :
    P {ω | ∑ i ∈ Finset.range n, X i ω ≤ n * x} ≤
      EReal.exp (-((n : EReal) * ldevRate (X 0) P x)) := by
  rw [ldev_le_exp_neg_iff hn, ldevRate_eq_iSup_nonpos hi hx]
  refine iSup_le fun θ => iSup_le fun h0 => ?_
  by_cases hθ : θ ∈ integrableExpSet (X 0) P
  · rw [ldev_term_of_mem hθ, ← ldev_le_exp_neg_iff hn]
    have h1 := measure_le_le_exp_cgf (n * x) h0 (ldev_integrable_sum hX hind hid n hθ)
    rw [ldev_cgf_sum hX hind hid n hθ] at h1
    simp only [Finset.sum_apply] at h1
    have h2 : (-((n : EReal) * ((θ * x - cgf (X 0) P θ : ℝ) : EReal))) =
        ((-θ * (n * x) + n * cgf (X 0) P θ : ℝ) : EReal) := by
      rw [← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_neg]
      congr 1
      ring
    rw [h2, EReal.exp_coe, ← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h1
  · rw [ldev_term_of_notMem (hX 0).aemeasurable hθ]
    exact bot_le

theorem ldev_exp_neg_anti (n : ℕ) {r s : EReal} (h : r ≤ s) :
    EReal.exp (-((n : EReal) * s)) ≤ EReal.exp (-((n : EReal) * r)) :=
  EReal.exp_monotone (EReal.neg_le_neg_iff.2
    (mul_le_mul_of_nonneg_left h (by exact_mod_cast Nat.zero_le n)))

/-- `P(S_n/n ∈ F) ≤ 2e^{-nI(F)}` for a closed set `F`. -/
theorem ldev_upper_closed [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hi : Integrable (X 0) P) {n : ℕ} (hn : 1 ≤ n) {F : Set ℝ} (hF : IsClosed F) :
    P {ω | (∑ i ∈ Finset.range n, X i ω) / n ∈ F} ≤
      2 * EReal.exp (-((n : EReal) * ⨅ x ∈ F, ldevRate (X 0) P x)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set m := ∫ ω, X 0 ω ∂P with hm
  have hA : P {ω | (∑ i ∈ Finset.range n, X i ω) / n ∈ F ∩ Ici m} ≤
      EReal.exp (-((n : EReal) * ⨅ x ∈ F, ldevRate (X 0) P x)) := by
    rcases (F ∩ Ici m).eq_empty_or_nonempty with he | hne
    · simp [he]
    · have hb : BddBelow (F ∩ Ici m) := ⟨m, fun x hx => hx.2⟩
      have hmem := (hF.inter isClosed_Ici).csInf_mem hne hb
      refine le_trans (measure_mono fun ω hω => ?_)
        ((ldev_upper_ge hX hind hid hi hn hmem.2).trans
          (ldev_exp_neg_anti n (iInf₂_le _ hmem.1)))
      have h1 : sInf (F ∩ Ici m) ≤ (∑ i ∈ Finset.range n, X i ω) / n := csInf_le hb hω
      have h2 := (le_div_iff₀ hn0).1 h1
      change (n : ℝ) * sInf (F ∩ Ici m) ≤ _
      linarith
  have hB : P {ω | (∑ i ∈ Finset.range n, X i ω) / n ∈ F ∩ Iic m} ≤
      EReal.exp (-((n : EReal) * ⨅ x ∈ F, ldevRate (X 0) P x)) := by
    rcases (F ∩ Iic m).eq_empty_or_nonempty with he | hne
    · simp [he]
    · have hb : BddAbove (F ∩ Iic m) := ⟨m, fun x hx => hx.2⟩
      have hmem := (hF.inter isClosed_Iic).csSup_mem hne hb
      refine le_trans (measure_mono fun ω hω => ?_)
        ((ldev_upper_le hX hind hid hi hn hmem.2).trans
          (ldev_exp_neg_anti n (iInf₂_le _ hmem.1)))
      have h1 : (∑ i ∈ Finset.range n, X i ω) / n ≤ sSup (F ∩ Iic m) := le_csSup hb hω
      have h2 := (div_le_iff₀ hn0).1 h1
      change _ ≤ (n : ℝ) * sSup (F ∩ Iic m)
      linarith
  rw [two_mul]
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans (add_le_add hA hB))
  rcases le_total m ((∑ i ∈ Finset.range n, X i ω) / n) with h | h
  · exact Or.inl ⟨hω, h⟩
  · exact Or.inr ⟨hω, h⟩

/-- **Theorem (Cramér's upper bound).** Let `X_1, X_2, …` be i.i.d. with the cumulant generating
function `Λ`, with `0` in the interior of `D_Λ`, the mean `m` and the rate function `I`. Let
`S_n = X_1 + ⋯ + X_n`. For each `n ≥ 1`: 1. `P(S_n ≥ nx) ≤ e^{-nI(x)}` for each `x ≥ m`;
2. `P(S_n ≤ nx) ≤ e^{-nI(x)}` for each `x ≤ m`; 3. `P(S_n/n ∈ F) ≤ 2e^{-nI(F)}` for each closed set
`F`, where `I(F) = inf_{x ∈ F} I(x)`. In Lean: the variables are `X 0, X 1, …`. -/
@[book "thm:ldev-upper"]
theorem ldev_upper [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h0 : 0 ∈ interior (ldevDomain (X 0) P)) {n : ℕ} (hn : 1 ≤ n) :
    (∀ x, ∫ ω, X 0 ω ∂P ≤ x → P {ω | n * x ≤ ∑ i ∈ Finset.range n, X i ω} ≤
      EReal.exp (-((n : EReal) * ldevRate (X 0) P x))) ∧
    (∀ x, x ≤ ∫ ω, X 0 ω ∂P → P {ω | ∑ i ∈ Finset.range n, X i ω ≤ n * x} ≤
      EReal.exp (-((n : EReal) * ldevRate (X 0) P x))) ∧
    ∀ F : Set ℝ, IsClosed F → P {ω | (∑ i ∈ Finset.range n, X i ω) / n ∈ F} ≤
      2 * EReal.exp (-((n : EReal) * ⨅ x ∈ F, ldevRate (X 0) P x)) := by
  rw [ldevDomain_eq (hX 0).aemeasurable] at h0
  have hi : Integrable (X 0) P := integrable_of_mem_interior_integrableExpSet h0
  exact ⟨fun x hx => ldev_upper_ge hX hind hid hi hn hx,
    fun x hx => ldev_upper_le hX hind hid hi hn hx,
    fun F hF => ldev_upper_closed hX hind hid hi hn hF⟩

end Upper

section Tilted

/-- **Definition (tilted law).** Let `X` have the law `μ` and the cumulant generating function `Λ`,
and let `θ ∈ D_Λ`. The tilted law of `μ` with the parameter `θ` is
`μ_θ(dy) = e^{θy - Λ(θ)} μ(dy)`. The passage from `μ` to `μ_θ` is called exponential tilting. -/
@[book "def:ldev-tilted"]
noncomputable def ldevTilted (μ : Measure ℝ) (θ : ℝ) : Measure ℝ :=
  μ.withDensity fun y => ENNReal.ofReal (Real.exp (θ * y - (ldevCumulant id μ θ).toReal))

theorem ldev_toReal_of_mem [IsProbabilityMeasure P] {X : Ω → ℝ} {θ : ℝ}
    (h : θ ∈ integrableExpSet X P) : (ldevCumulant X P θ).toReal = cgf X P θ := by
  rw [ldevCumulant_of_mem h, EReal.toReal_coe]

theorem ldev_toReal_eventuallyEq [IsProbabilityMeasure P] {X : Ω → ℝ} {θ : ℝ}
    (h : θ ∈ interior (integrableExpSet X P)) :
    (fun t => (ldevCumulant X P t).toReal) =ᶠ[𝓝 θ] cgf X P := by
  filter_upwards [isOpen_interior.mem_nhds h] with t ht
  exact ldev_toReal_of_mem (interior_subset ht)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The tilted law is Mathlib's `Measure.tilted`. -/
theorem ldevTilted_eq {θ : ℝ} (h : θ ∈ integrableExpSet id μ) :
    ldevTilted μ θ = μ.tilted (fun y => θ * id y) := by
  ext s hs
  have h' : Integrable (fun y : ℝ => Real.exp (θ * id y)) μ := h
  rw [ldevTilted, withDensity_apply _ hs, tilted_mul_apply_cgf' hs h', ldev_toReal_of_mem h]
  rfl

theorem ldevTilted_isProbabilityMeasure {θ : ℝ} (h : θ ∈ integrableExpSet id μ) :
    IsProbabilityMeasure (ldevTilted μ θ) := by
  rw [ldevTilted_eq h]
  exact isProbabilityMeasure_tilted h

/-- The cumulant generating function of the tilted law is `t ↦ Λ(θ + t) - Λ(θ)`. -/
theorem ldevCumulant_tilted {θ : ℝ} (h : θ ∈ integrableExpSet id μ) (t : ℝ) :
    ldevCumulant id (ldevTilted μ θ) t = ldevCumulant id μ (θ + t) - ldevCumulant id μ θ := by
  have h1 : ∫⁻ y, ENNReal.ofReal (Real.exp (t * id y)) ∂(ldevTilted μ θ) =
      ENNReal.ofReal (Real.exp (-cgf id μ θ)) *
        ∫⁻ y, ENNReal.ofReal (Real.exp ((θ + t) * id y)) ∂μ := by
    rw [ldevTilted, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun y => ?_
    rw [Pi.mul_apply, ldev_toReal_of_mem h, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
    congr 2
    simp only [id]
    ring
  rw [ldevCumulant, h1, ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _),
    Real.log_exp, ldevCumulant_of_mem h, sub_eq_add_neg, add_comm, EReal.coe_neg]
  rfl

theorem ldevTilted_mean {θ : ℝ} (h : θ ∈ interior (integrableExpSet id μ)) :
    ∫ y, y ∂(ldevTilted μ θ) = deriv (cgf id μ) θ := by
  rw [ldevTilted_eq (interior_subset h)]
  exact integral_tilted_mul_self h

theorem ldevTilted_variance {θ : ℝ} (h : θ ∈ interior (integrableExpSet id μ)) :
    variance id (ldevTilted μ θ) = iteratedDeriv 2 (cgf id μ) θ := by
  rw [ldevTilted_eq (interior_subset h)]
  exact variance_tilted_mul h

theorem ldevTilted_memLp {θ : ℝ} (h : θ ∈ interior (integrableExpSet id μ)) :
    MemLp id 2 (ldevTilted μ θ) := by
  rw [ldevTilted_eq (interior_subset h)]
  exact memLp_tilted_mul h 2

/-- The change of probability for a sample of `n` variables: the density is `e^{θS_n - nΛ(θ)}`. -/
noncomputable def ldevSampleTilt {n : ℕ} (P : Measure Ω) (X : Fin n → Ω → ℝ) (μ : Measure ℝ)
    (θ : ℝ) : Measure Ω :=
  P.withDensity fun ω => ENNReal.ofReal
    (Real.exp (θ * ∑ i, X i ω - n * (ldevCumulant id μ θ).toReal))

/-- Under the changed probability, the sample has the product of the tilted laws as its law. -/
theorem ldevSampleTilt_map {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = μ) {θ : ℝ}
    (h : θ ∈ integrableExpSet id μ) :
    (ldevSampleTilt P X μ θ).map (fun ω i => X i ω) =
      Measure.pi fun _ : Fin n => ldevTilted μ θ := by
  have := ldevTilted_isProbabilityMeasure h
  have hV : Measurable fun ω i => X i ω := measurable_pi_iff.2 hX
  refine (Measure.pi_eq fun s hs => ?_).symm
  set c := (ldevCumulant id μ θ).toReal
  set g : Fin n → ℝ → ℝ≥0∞ := fun i =>
    (s i).indicator fun y => ENNReal.ofReal (Real.exp (θ * y - c)) with hg
  have hgm : ∀ i, Measurable (g i) := fun i =>
    Measurable.indicator (by fun_prop) (hs i)
  have hpre : (fun ω i => X i ω) ⁻¹' (univ.pi s) = ⋂ i, X i ⁻¹' s i := by
    ext ω
    simp
  have hSm : MeasurableSet (⋂ i, X i ⁻¹' s i) := MeasurableSet.iInter fun i => hX i (hs i)
  have h1 : ∀ ω, (⋂ i, X i ⁻¹' s i).indicator (fun ω => ENNReal.ofReal
      (Real.exp (θ * ∑ i, X i ω - n * c))) ω = ∏ i, (g i ∘ X i) ω := fun ω => by
    by_cases hω : ω ∈ ⋂ i, X i ⁻¹' s i
    · have h2 : ∀ i, X i ω ∈ s i := fun i => mem_iInter.1 hω i
      rw [indicator_of_mem hω]
      have h3 : ∀ i, (g i ∘ X i) ω = ENNReal.ofReal (Real.exp (θ * X i ω - c)) := fun i =>
        indicator_of_mem (h2 i) fun y => ENNReal.ofReal (Real.exp (θ * y - c))
      rw [Finset.prod_congr rfl fun i _ => h3 i,
        ← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    · rw [indicator_of_notMem hω]
      simp only [mem_iInter, not_forall] at hω
      obtain ⟨i, hi⟩ := hω
      refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
      exact indicator_of_notMem (s := s i) (a := X i ω) hi
        fun y => ENNReal.ofReal (Real.exp (θ * y - c))
  rw [Measure.map_apply hV (MeasurableSet.univ_pi hs), hpre, ldevSampleTilt,
    withDensity_apply _ hSm, ← lintegral_indicator hSm, lintegral_congr h1,
    lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ (hind.comp g hgm)
      fun i => (hgm i).comp (hX i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h5 := lintegral_map (μ := P) (hgm i) (hX i)
  rw [hlaw i] at h5
  refine h5.symm.trans ?_
  rw [ldevTilted, withDensity_apply _ (hs i)]
  exact lintegral_indicator (hs i) _

theorem ldevSampleTilt_spec {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = μ) {θ : ℝ}
    (h : θ ∈ integrableExpSet id μ) :
    IsProbabilityMeasure (ldevSampleTilt P X μ θ) ∧ iIndepFun X (ldevSampleTilt P X μ θ) ∧
      ∀ i, (ldevSampleTilt P X μ θ).map (X i) = ldevTilted μ θ := by
  have := ldevTilted_isProbabilityMeasure h
  have hV : Measurable fun ω i => X i ω := measurable_pi_iff.2 hX
  have h1 := ldevSampleTilt_map hX hind hlaw h
  have hp : IsProbabilityMeasure (ldevSampleTilt P X μ θ) := by
    constructor
    have h2 := congrArg (fun ν : Measure (Fin n → ℝ) => ν univ) h1
    simpa [Measure.map_apply hV MeasurableSet.univ] using h2
  have h3 : ∀ i, (ldevSampleTilt P X μ θ).map (X i) = ldevTilted μ θ := fun i => by
    have h4 := (measurePreserving_eval (fun _ : Fin n => ldevTilted μ θ) i).map_eq
    rw [← h1, Measure.map_map (measurable_pi_apply i) hV] at h4
    exact h4
  refine ⟨hp, ?_, h3⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable, h1]
  simp_rw [h3]

/-- `P(A) = E_θ[e^{-θS_n + nΛ(θ)} 1_A]`, in the form for a function `f ≥ 0`. -/
theorem ldevSampleTilt_lintegral {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (μ : Measure ℝ) (θ : ℝ) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * ∑ i, X i ω + n * (ldevCumulant id μ θ).toReal)) * f ω
      ∂(ldevSampleTilt P X μ θ) = ∫⁻ ω, f ω ∂P := by
  have hS : Measurable fun ω => ∑ i, X i ω := Finset.measurable_sum _ fun i _ => hX i
  rw [ldevSampleTilt, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lintegral_congr fun ω => ?_
  rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have h1 : θ * ∑ i, X i ω - n * (ldevCumulant id μ θ).toReal +
      (-θ * ∑ i, X i ω + n * (ldevCumulant id μ θ).toReal) = 0 := by ring
  rw [h1, Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- `Λ'' > 0` in the interior of `D_Λ` when `X` is not constant almost surely. -/
theorem ldev_second_deriv_pos [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hc : ¬ ∃ c : ℝ, X =ᵐ[P] fun _ => c) {θ : ℝ} (h : θ ∈ interior (integrableExpSet X P)) :
    0 < iteratedDeriv 2 (cgf X P) θ := by
  rw [iteratedDeriv_two_cgf_eq_integral h]
  refine div_pos ?_ (mgf_pos (interior_subset h))
  set c := deriv (cgf X P) θ
  have hnn : 0 ≤ fun ω => (X ω - c) ^ 2 * Real.exp (θ * X ω) := fun ω =>
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  refine lt_of_le_of_ne (integral_nonneg hnn) fun h0 => hc ⟨c, ?_⟩
  have hi : Integrable (fun ω => (X ω - c) ^ 2 * Real.exp (θ * X ω)) P := by
    have h2 := integrable_pow_mul_exp_of_mem_interior_integrableExpSet h 2
    have h1 := integrable_pow_mul_exp_of_mem_interior_integrableExpSet h 1
    have h3 : Integrable (fun ω => Real.exp (θ * X ω)) P := interior_subset h
    refine ((h2.sub (h1.const_mul (2 * c))).add (h3.const_mul (c ^ 2))).congr
      (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg hnn hi).1 h0.symm] with ω hω
  have h4 : (X ω - c) ^ 2 * Real.exp (θ * X ω) = 0 := hω
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
  · exact absurd h5 (Real.exp_pos _).ne'

theorem ldev_deriv_strictMonoOn [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hc : ¬ ∃ c : ℝ, X =ᵐ[P] fun _ => c) :
    StrictMonoOn (deriv (cgf X P)) (interior (integrableExpSet X P)) := by
  have han : AnalyticOnNhd ℝ (cgf X P) (interior (integrableExpSet X P)) := analyticOnNhd_cgf
  refine strictMonoOn_of_deriv_pos convex_integrableExpSet.interior
    han.deriv.continuousOn fun θ hθ => ?_
  rw [interior_interior] at hθ
  have h1 := ldev_second_deriv_pos hc hθ
  rwa [iteratedDeriv_succ, iteratedDeriv_one] at h1

/-- **Proposition (the tilted law and its mean).** Let `θ` be an interior point of `D_Λ`. 1. `μ_θ`
has the cumulant generating function `t ↦ Λ(θ + t) - Λ(θ)`, the mean `Λ'(θ)` and the variance
`Λ''(θ)`. 2. Let `X_1, …, X_n` be i.i.d. with the law `μ` under `P`, and let `P_θ` have the density
`e^{θS_n - nΛ(θ)}` with respect to `P`. Under `P_θ`, the variables `X_1, …, X_n` are i.i.d. with the
law `μ_θ`. 3. For each event `A` that depends only on `X_1, …, X_n`,
`P(A) = E_θ[e^{-θS_n + nΛ(θ)} 1_A]`. 4. If `X` is not constant almost surely, then `Λ'' > 0` on the
interior of `D_Λ`, and `Λ'` is strictly increasing there. In Lean: `X` is the identity on `ℝ` with
the law `μ`, and part 3 holds for each event `A`. -/
@[book "prop:ldev-tilted-mean"]
theorem ldev_tilted_mean {θ : ℝ} (hθ : θ ∈ interior (ldevDomain id μ)) :
    (IsProbabilityMeasure (ldevTilted μ θ) ∧
      (∀ t, ldevCumulant id (ldevTilted μ θ) t =
        ldevCumulant id μ (θ + t) - ldevCumulant id μ θ) ∧
      ∫ y, y ∂(ldevTilted μ θ) = deriv (fun t => (ldevCumulant id μ t).toReal) θ ∧
      variance id (ldevTilted μ θ) =
        iteratedDeriv 2 (fun t => (ldevCumulant id μ t).toReal) θ) ∧
    (∀ (n : ℕ) (X : Fin n → Ω → ℝ), (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i, P.map (X i) = μ) →
      (IsProbabilityMeasure (ldevSampleTilt P X μ θ) ∧ iIndepFun X (ldevSampleTilt P X μ θ) ∧
        ∀ i, (ldevSampleTilt P X μ θ).map (X i) = ldevTilted μ θ) ∧
      ∀ A, MeasurableSet A → P A = ∫⁻ ω, ENNReal.ofReal
        (Real.exp (-θ * ∑ i, X i ω + n * (ldevCumulant id μ θ).toReal)) *
          A.indicator 1 ω ∂(ldevSampleTilt P X μ θ)) ∧
    ((¬ ∃ c : ℝ, ∀ᵐ y ∂μ, y = c) →
      (∀ t ∈ interior (ldevDomain id μ),
        0 < iteratedDeriv 2 (fun t => (ldevCumulant id μ t).toReal) t) ∧
      StrictMonoOn (deriv fun t => (ldevCumulant id μ t).toReal) (interior (ldevDomain id μ))) := by
  rw [ldevDomain_eq aemeasurable_id] at hθ ⊢
  have h := interior_subset hθ
  refine ⟨⟨ldevTilted_isProbabilityMeasure h, ldevCumulant_tilted h, ?_, ?_⟩,
    fun n X hX hind hlaw => ⟨ldevSampleTilt_spec hX hind hlaw h, fun A hA => ?_⟩, fun hc => ?_⟩
  · rw [ldevTilted_mean hθ, (ldev_toReal_eventuallyEq hθ).deriv_eq]
  · rw [ldevTilted_variance hθ, (ldev_toReal_eventuallyEq hθ).iteratedDeriv_eq]
  · rw [ldevSampleTilt_lintegral hX μ θ (measurable_one.indicator hA), lintegral_indicator_one hA]
  · have hc' : ¬ ∃ c : ℝ, (id : ℝ → ℝ) =ᵐ[μ] fun _ => c := hc
    refine ⟨fun t ht => ?_, fun s hs t ht hst => ?_⟩
    · rw [(ldev_toReal_eventuallyEq ht).iteratedDeriv_eq]
      exact ldev_second_deriv_pos hc' ht
    · rw [(ldev_toReal_eventuallyEq hs).deriv_eq, (ldev_toReal_eventuallyEq ht).deriv_eq]
      exact ldev_deriv_strictMonoOn hc' hs ht hst

end Tilted

section Principle

/-- **Definition (large deviation principle).** Let `I : ℝ → [0, ∞]` be lower semicontinuous.
Probabilities `ν_1, ν_2, …` on `ℝ` satisfy the large deviation principle with the rate function `I`
if `limsup (1/n) log ν_n(F) ≤ -inf_{x ∈ F} I(x)` for each closed `F` and
`liminf (1/n) log ν_n(G) ≥ -inf_{x ∈ G} I(x)` for each open `G`. The same definition applies to
probabilities on a metric space. In Lean: the space is any topological space with a σ-algebra, and
the logarithm has values in `[-∞, ∞]`. -/
@[book "def:ldev-ldp"]
structure ldevPrinciple {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (ν : ℕ → Measure E)
    (I : E → EReal) : Prop where
  /-- The rate function is lower semicontinuous. -/
  lowerSemicontinuous : LowerSemicontinuous I
  /-- The rate function has values in `[0, ∞]`. -/
  nonneg : ∀ x, 0 ≤ I x
  /-- The upper bound for closed sets. -/
  upper : ∀ F, IsClosed F →
    limsup (fun n : ℕ => ENNReal.log (ν n F) / (n : EReal)) atTop ≤ -⨅ x ∈ F, I x
  /-- The lower bound for open sets. -/
  lower : ∀ G, IsOpen G →
    -⨅ x ∈ G, I x ≤ liminf (fun n : ℕ => ENNReal.log (ν n G) / (n : EReal)) atTop

/-- A bound `p_n ≤ C(n) e^{-nr}` with `(1/n) log C(n) → 0` gives `limsup (1/n) log p_n ≤ -r`. -/
theorem ldev_limsup_le {p : ℕ → ℝ≥0∞} {C : ℕ → ℝ} {r : EReal} (hC : ∀ n, 0 < C n)
    (hC0 : Tendsto (fun n : ℕ => Real.log (C n) / n) atTop (𝓝 0))
    (h : ∀ᶠ n : ℕ in atTop, p n ≤ ENNReal.ofReal (C n) * EReal.exp (-((n : EReal) * r))) :
    limsup (fun n : ℕ => ENNReal.log (p n) / (n : EReal)) atTop ≤ -r := by
  have h1 : Tendsto (fun n : ℕ => ((Real.log (C n) / n : ℝ) : EReal) + -r) atTop
      (𝓝 ((0 : ℝ) + -r)) := by
    have h2 : ContinuousAt (fun q : EReal × EReal => q.1 + q.2) (((0 : ℝ) : EReal), -r) :=
      EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
    exact h2.tendsto.comp ((EReal.tendsto_coe.2 hC0).prodMk_nhds tendsto_const_nhds)
  rw [EReal.coe_zero, zero_add] at h1
  rw [← h1.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  have h0 : (0 : EReal) < (n : EReal) := by exact_mod_cast hn1
  have h3 : (n : EReal) ≠ ⊤ := EReal.natCast_ne_top n
  have h4 : (n : EReal) ≠ ⊥ := EReal.natCast_ne_bot n
  have h5 := ENNReal.log_monotone hn
  rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (hC n), EReal.log_exp] at h5
  refine (EReal.div_le_div_right_of_nonneg h0.le h5).trans (le_of_eq ?_)
  rw [EReal.add_div_of_nonneg_right h0.le, EReal.coe_div, EReal.coe_natCast]
  congr 1
  rw [← mul_neg, mul_comm, ← EReal.mul_div_right, EReal.div_mul_cancel h4 h3 h0.ne']

/-- A real number below `(1/n) log p_n` for large `n`. -/
theorem ldev_le_liminf {p : ℕ → ℝ≥0∞} {a : ℝ} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 a))
    (h : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (Real.exp (n * b n)) ≤ p n) :
    (a : EReal) ≤ liminf (fun n : ℕ => ENNReal.log (p n) / (n : EReal)) atTop := by
  rw [← (EReal.tendsto_coe.2 hb).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  have h0 : (0 : EReal) < (n : EReal) := by exact_mod_cast hn1
  have h3 : (n : EReal) ≠ ⊤ := EReal.natCast_ne_top n
  have h5 := ENNReal.log_monotone hn
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at h5
  rw [EReal.le_div_iff_mul_le h0 h3, ← EReal.coe_natCast, ← EReal.coe_mul, mul_comm]
  exact h5

end Principle

section Cramer

theorem ldev_neg_log_le_rate [IsProbabilityMeasure P] {X : Ω → ℝ} (θ x : ℝ) :
    -ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (X ω - x))) ∂P) ≤ ldevRate X P x := by
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (X ω - x))) ∂P =
      ENNReal.ofReal (Real.exp (-(θ * x))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X ω)) ∂P := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  refine le_trans (le_of_eq ?_) (ldev_term_le_rate θ x)
  rw [h1, ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    EReal.neg_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)), EReal.coe_neg,
    neg_neg]
  rfl

/-- If `X` is almost surely on one side of `x`, then `I(x) ≥ -log P(X = x)`. -/
theorem ldev_neg_log_atom_le [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {s x : ℝ}
    (hs : s ≠ 0) (h : ∀ᵐ ω ∂P, s * (X ω - x) ≤ 0) :
    -ENNReal.log (P {ω | X ω = x}) ≤ ldevRate X P x := by
  have hm : MeasurableSet {ω | X ω = x} := hX (measurableSet_singleton x)
  have h1 : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (Real.exp ((n * s) * (X ω - x))) ∂P) atTop
      (𝓝 (P {ω | X ω = x})) := by
    rw [← lintegral_indicator_one hm]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => by fun_prop)
      (fun n => ?_) (by simp) ?_
    · filter_upwards [h] with ω hω
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
      rw [mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hω
    · filter_upwards [h] with ω hω
      by_cases he : X ω = x
      · have h2 : ω ∈ {ω | X ω = x} := he
        rw [indicator_of_mem h2]
        simp [he]
      · have h2 : ω ∉ {ω | X ω = x} := he
        rw [indicator_of_notMem h2, ← ENNReal.ofReal_zero]
        have h3 : s * (X ω - x) < 0 :=
          lt_of_le_of_ne hω (mul_ne_zero hs (sub_ne_zero.2 he))
        have h4 : Tendsto (fun n : ℕ => (n : ℝ) * (s * (X ω - x))) atTop atBot :=
          tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg h3
        refine ENNReal.tendsto_ofReal ((Real.tendsto_exp_atBot.comp h4).congr fun n => ?_)
        simp only [Function.comp_apply, mul_assoc]
  have h5 : Tendsto (fun n : ℕ => -ENNReal.log
      (∫⁻ ω, ENNReal.ofReal (Real.exp ((n * s) * (X ω - x))) ∂P)) atTop
      (𝓝 (-ENNReal.log (P {ω | X ω = x}))) :=
    (continuous_neg.tendsto _).comp ((ENNReal.continuous_log.tendsto _).comp h1)
  exact le_of_tendsto h5 (Eventually.of_forall fun n => ldev_neg_log_le_rate _ x)

/-- If `X` takes values on both sides of `x`, then `θ ↦ θx - Λ(θ)` has a maximum. -/
theorem ldev_exists_tilt [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hΛ : ∀ θ, θ ∈ integrableExpSet X P) {x : ℝ} (h1 : P {ω | x < X ω} ≠ 0)
    (h2 : P {ω | X ω < x} ≠ 0) : ∃ θ, deriv (cgf X P) θ = x := by
  have huniv : integrableExpSet X P = univ := eq_univ_of_forall hΛ
  have hint : ∀ θ, θ ∈ interior (integrableExpSet X P) := fun θ => by simp [huniv]
  have hd : ∀ θ, HasDerivAt (cgf X P) (deriv (cgf X P) θ) θ := fun θ =>
    (analyticAt_cgf (hint θ)).differentiableAt.hasDerivAt
  have hup : ∃ ε > 0, P {ω | x + ε ≤ X ω} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine h1 (measure_mono_null (t := ⋃ n : ℕ, {ω | x + 1 / (n + 1) ≤ X ω}) (fun ω hω => ?_)
      (measure_iUnion_null fun n => hcon _ Nat.one_div_pos_of_nat))
    have hω' : x < X ω := hω
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hω')
    exact mem_iUnion.2 ⟨n, by change x + 1 / ((n : ℝ) + 1) ≤ X ω; linarith⟩
  have hdn : ∃ ε > 0, P {ω | X ω ≤ x - ε} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine h2 (measure_mono_null (t := ⋃ n : ℕ, {ω | X ω ≤ x - 1 / (n + 1)}) (fun ω hω => ?_)
      (measure_iUnion_null fun n => hcon _ Nat.one_div_pos_of_nat))
    have hω' : X ω < x := hω
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hω')
    exact mem_iUnion.2 ⟨n, by change X ω ≤ x - 1 / ((n : ℝ) + 1); linarith⟩
  obtain ⟨a, ha, hPa⟩ := hup
  obtain ⟨b, hb, hPb⟩ := hdn
  have hPa' : 0 < P.real {ω | x + a ≤ X ω} := ENNReal.toReal_pos hPa (measure_ne_top _ _)
  have hPb' : 0 < P.real {ω | X ω ≤ x - b} := ENNReal.toReal_pos hPb (measure_ne_top _ _)
  have hlt : Tendsto (fun θ => cgf X P θ - θ * x) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _
      (Real.log (P.real {ω | x + a ≤ X ω})) (tendsto_id.atTop_mul_const ha))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with θ hθ
    have h3 := Real.log_le_log hPa' (measure_ge_le_exp_cgf (x + a) hθ (hΛ θ))
    rw [Real.log_exp] at h3
    simp only [id]
    linarith
  have hlb : Tendsto (fun θ => cgf X P θ - θ * x) atBot atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _
      (Real.log (P.real {ω | X ω ≤ x - b})) (tendsto_id.atBot_mul_const_of_neg (neg_neg_of_pos hb)))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with θ hθ
    have h3 := Real.log_le_log hPb' (measure_le_le_exp_cgf (x - b) hθ (hΛ θ))
    rw [Real.log_exp] at h3
    simp only [id]
    linarith
  have hcont : Continuous fun θ => cgf X P θ - θ * x :=
    (continuous_iff_continuousAt.2 fun θ => (hd θ).continuousAt).sub (by fun_prop)
  obtain ⟨θ, hθ⟩ := hcont.exists_forall_le (by
    rw [cocompact_eq_atBot_atTop]
    exact hlb.sup hlt)
  refine ⟨θ, ?_⟩
  have h4 : HasDerivAt (fun θ => cgf X P θ - θ * x) (deriv (cgf X P) θ - x) θ := by
    exact ((hd θ).sub ((hasDerivAt_id θ).mul_const x)).congr_deriv (by rw [one_mul])
  have h5 : IsLocalMin (fun θ => cgf X P θ - θ * x) θ := Eventually.of_forall hθ
  exact sub_eq_zero.1 (h5.hasDerivAt_eq_zero h4)

variable {X : ℕ → Ω → ℝ}

/-- `P(S_n = nx) ≥ P(X_1 = x)^n`. -/
theorem ldev_atom_pow_le (_hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) (x : ℝ) :
    P {ω | X 0 ω = x} ^ n ≤ P {ω | ∑ i ∈ Finset.range n, X i ω = n * x} := by
  have h1 := hind.measure_inter_preimage_eq_mul (Finset.range n) (sets := fun _ => {x})
    fun i _ => measurableSet_singleton x
  have h2 : ∀ i, P (X i ⁻¹' {x}) = P {ω | X 0 ω = x} := fun i =>
    (hid i).measure_mem_eq (measurableSet_singleton x)
  simp_rw [h2, Finset.prod_const, Finset.card_range] at h1
  rw [← h1]
  refine measure_mono fun ω hω => ?_
  have h3 : ∀ i ∈ Finset.range n, X i ω = x := fun i hi => by
    simpa using mem_iInter₂.1 hω i hi
  change ∑ i ∈ Finset.range n, X i ω = n * x
  rw [Finset.sum_congr rfl h3]
  simp

theorem ldev_atom_liminf (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) {x : ℝ} {p : ℕ → ℝ≥0∞}
    (hp : ∀ᶠ n : ℕ in atTop, P {ω | ∑ i ∈ Finset.range n, X i ω = n * x} ≤ p n) :
    ENNReal.log (P {ω | X 0 ω = x}) ≤
      liminf (fun n : ℕ => ENNReal.log (p n) / (n : EReal)) atTop := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hp, eventually_ge_atTop 1] with n hn hn1
  have h0 : (0 : EReal) < (n : EReal) := by exact_mod_cast hn1
  rw [EReal.le_div_iff_mul_le h0 (EReal.natCast_ne_top n), mul_comm, ← ENNReal.log_pow]
  exact ENNReal.log_monotone ((ldev_atom_pow_le hX hind hid n x).trans hn)

/-- The bound from below by tilting: with `Λ'(θ) = x`, the probability of a set that contains the
points near `x` is not much smaller than `e^{-nI(x)}`. -/
theorem ldev_tilt_liminf [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P) {θ x : ℝ}
    (hθ : θ ∈ interior (integrableExpSet (X 0) P)) (hx : deriv (cgf (X 0) P) θ = x) {G : Set ℝ}
    (hG : G ∈ 𝓝 x) : -ldevRate (X 0) P x ≤ liminf (fun n : ℕ =>
      ENNReal.log (P {ω | (∑ i ∈ Finset.range n, X i ω) / n ∈ G}) / (n : EReal)) atTop := by
  set μ := P.map (X 0) with hμ
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (P.map (X 0)))
  have hset : integrableExpSet id μ = integrableExpSet (X 0) P := by
    rw [← ldevDomain_eq aemeasurable_id, ← ldevDomain_eq (hX 0).aemeasurable, ldevDomain,
      ldevDomain, hμ, ldevCumulant_map (hX 0).aemeasurable]
  have hcgf : cgf id μ = cgf (X 0) P := by
    funext t
    rw [cgf, cgf, hμ, mgf_id_map (hX 0).aemeasurable]
  have hθ' : θ ∈ interior (integrableExpSet id μ) := by rwa [hset]
  have hΛ : (ldevCumulant id μ θ).toReal = cgf (X 0) P θ := by
    rw [ldev_toReal_of_mem (interior_subset hθ'), hcgf]
  have hmean : ∫ y, y ∂(ldevTilted μ θ) = x := by rw [ldevTilted_mean hθ', hcgf, hx]
  have hprob := ldevTilted_isProbabilityMeasure (interior_subset hθ')
  rw [ldevRate_eq_of_deriv hθ hx, ← EReal.coe_neg]
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz => ?_
  have hz' : z < -(θ * x - cgf (X 0) P θ) := EReal.coe_lt_coe_iff.1 hz
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 hG
  set c := cgf (X 0) P θ with hc
  set δ := min (δ₀ / 2) ((-(θ * x - c) - z) / (|θ| + 1)) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (div_pos (sub_pos.2 hz') (by positivity))
  have hδ1 : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ2 : |θ| * δ ≤ -(θ * x - c) - z := by
    have h1 : δ * (|θ| + 1) ≤ -(θ * x - c) - z :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [hδ.le]
  set v := variance id (ldevTilted μ θ) with hv
  have hlim : Tendsto (fun n : ℕ => z + -Real.log 2 / n) atTop (𝓝 z) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (-Real.log 2)).const_add z
  refine ldev_le_liminf hlim ?_
  have hN : ∀ᶠ n : ℕ in atTop, v / (n * δ ^ 2) ≤ 1 / 2 := by
    have h1 : Tendsto (fun n : ℕ => v / δ ^ 2 / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    filter_upwards [h1.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
    rw [div_div, mul_comm (δ ^ 2)] at hn
    exact hn.le
  filter_upwards [hN, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set Y : Fin n → Ω → ℝ := fun i => X i with hY
  have hYm : ∀ i, Measurable (Y i) := fun i => hX i
  have hYind : iIndepFun Y P := hind.precomp Fin.val_injective
  have hYlaw : ∀ i, P.map (Y i) = μ := fun i => (hid i).map_eq
  obtain ⟨hQ, hQind, hQlaw⟩ := ldevSampleTilt_spec hYm hYind hYlaw (interior_subset hθ')
  set Q := ldevSampleTilt P Y μ θ with hQdef
  set S : Ω → ℝ := fun ω => ∑ i, Y i ω with hS
  have hSm : Measurable S := Finset.measurable_sum _ fun i _ => hYm i
  have hSr : ∀ ω, ∑ i ∈ Finset.range n, X i ω = S ω := fun ω =>
    Finset.sum_range fun i => X i ω
  have hYL : ∀ i, MemLp (Y i) 2 Q := fun i => by
    have h1 := ldevTilted_memLp hθ'
    rw [← hQlaw i] at h1
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hYm i).aemeasurable).1 h1
  have hYmean : ∀ i, ∫ ω, Y i ω ∂Q = x := fun i => by
    have h1 := integral_map (hYm i).aemeasurable (f := fun y : ℝ => y) (μ := Q)
      aestronglyMeasurable_id
    rw [hQlaw i, hmean] at h1
    exact h1.symm
  have hYvar : ∀ i, variance (Y i) Q = v := fun i => by
    rw [hv, ← hQlaw i, variance_map aemeasurable_id (hYm i).aemeasurable]
    rfl
  have hSfun : S = ∑ i, Y i := by
    funext ω
    simp [hS]
  have hSmean : ∫ ω, S ω ∂Q = n * x := by
    rw [hS, integral_finsetSum _ fun i _ => (hYL i).integrable one_le_two]
    simp [hYmean]
  have hSvar : variance S Q = n * v := by
    rw [hSfun, IndepFun.variance_sum (fun i _ => hYL i)
      fun i _ j _ hij => hQind.indepFun hij]
    simp [hYvar]
  have hSL : MemLp S 2 Q := by
    rw [hSfun]
    exact memLp_finsetSum' _ fun i _ => hYL i
  set A : Set Ω := {ω | |S ω - n * x| < n * δ} with hA
  have hAm : MeasurableSet A := measurableSet_lt
    (continuous_abs.measurable.comp (hSm.sub_const _)) measurable_const
  have hQA : ENNReal.ofReal (1 / 2) ≤ Q A := by
    have h1 := meas_ge_le_variance_div_sq hSL (mul_pos hn0 hδ)
    rw [hSmean, hSvar] at h1
    have h2 : n * v / (n * δ) ^ 2 = v / (n * δ ^ 2) := by
      field_simp
    rw [h2] at h1
    have h3 : Aᶜ = {ω | n * δ ≤ |S ω - n * x|} := by
      ext ω
      simp [hA]
    have h4 : Q.real Aᶜ ≤ 1 / 2 := by
      rw [h3]
      refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (h1.trans (ENNReal.ofReal_le_ofReal hn))
    rw [probReal_compl_eq_one_sub hAm] at h4
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsub : A ⊆ {ω | (∑ i ∈ Finset.range n, X i ω) / n ∈ G} := fun ω hω => by
    refine hball ?_
    have h1 : |S ω - n * x| < n * δ := hω
    rw [Metric.mem_ball, Real.dist_eq, hSr]
    have h2 : S ω / n - x = (S ω - n * x) / n := by
      field_simp
    rw [h2, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
    nlinarith
  refine le_trans ?_ (measure_mono hsub)
  have h5 : P A = ∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * ∑ i, Y i ω + n * c)) *
      A.indicator 1 ω ∂Q := by
    rw [← lintegral_indicator_one hAm,
      ← ldevSampleTilt_lintegral hYm μ θ (measurable_one.indicator hAm), hΛ]
  rw [h5]
  have h6 : ∀ ω, ENNReal.ofReal (Real.exp (n * z)) * A.indicator 1 ω ≤
      ENNReal.ofReal (Real.exp (-θ * ∑ i, Y i ω + n * c)) * A.indicator 1 ω := fun ω => by
    by_cases hω : ω ∈ A
    · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
      have h7 : |S ω - n * x| < n * δ := hω
      have h8 : θ * (S ω - n * x) ≤ |θ| * (n * δ) :=
        (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left h7.le (abs_nonneg θ)))
      have h9 := mul_le_mul_of_nonneg_left hδ2 hn0.le
      change (n : ℝ) * z ≤ -θ * S ω + n * c
      nlinarith [h8, h9]
    · simp [indicator_of_notMem hω]
  refine le_trans ?_ (lintegral_mono h6)
  rw [lintegral_const_mul _ (measurable_one.indicator hAm), lintegral_indicator_one hAm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hQA _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have h10 : (n : ℝ) * (z + -Real.log 2 / n) = n * z + -Real.log 2 := by
    field_simp
  rw [h10, Real.exp_add, Real.exp_neg, Real.exp_log two_pos, one_div]

/-- The bound from below at a point `x` of an open set. -/
theorem ldev_lower_point [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hΛ : ∀ θ, θ ∈ integrableExpSet (X 0) P) {x : ℝ} {G : Set ℝ} (hG : G ∈ 𝓝 x) :
    -ldevRate (X 0) P x ≤ liminf (fun n : ℕ =>
      ENNReal.log (P {ω | (∑ i ∈ Finset.range n, X i ω) / n ∈ G}) / (n : EReal)) atTop := by
  have hatom : ∀ᶠ n : ℕ in atTop, P {ω | ∑ i ∈ Finset.range n, X i ω = n * x} ≤
      P {ω | (∑ i ∈ Finset.range n, X i ω) / n ∈ G} := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measure_mono fun ω hω => ?_
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
    have h1 : ∑ i ∈ Finset.range n, X i ω = n * x := hω
    change (∑ i ∈ Finset.range n, X i ω) / n ∈ G
    rw [h1, mul_div_cancel_left₀ _ hn0]
    exact mem_of_mem_nhds hG
  by_cases h1 : P {ω | x < X 0 ω} = 0
  · refine le_trans ?_ (ldev_atom_liminf hX hind hid hatom)
    refine EReal.neg_le_of_neg_le (ldev_neg_log_atom_le (hX 0) one_ne_zero ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with ω hω
    have h2 : X 0 ω ≤ x := not_lt.1 hω
    linarith
  by_cases h2 : P {ω | X 0 ω < x} = 0
  · refine le_trans ?_ (ldev_atom_liminf hX hind hid hatom)
    refine EReal.neg_le_of_neg_le (ldev_neg_log_atom_le (hX 0) (neg_ne_zero.2 one_ne_zero) ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with ω hω
    have h3 : x ≤ X 0 ω := not_lt.1 hω
    linarith
  obtain ⟨θ, hθ⟩ := ldev_exists_tilt hΛ h1 h2
  have huniv : integrableExpSet (X 0) P = univ := eq_univ_of_forall hΛ
  exact ldev_tilt_liminf hX hind hid (by simp [huniv]) hθ hG

theorem ldev_rate_ne_top [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hΛ : ∀ θ, θ ∈ integrableExpSet Y P) {x : ℝ} (h1 : P {ω | x < Y ω} ≠ 0)
    (h2 : P {ω | Y ω < x} ≠ 0) : ∃ a : ℝ, ldevRate Y P x = (a : EReal) := by
  obtain ⟨θ, hθ⟩ := ldev_exists_tilt hΛ h1 h2
  have huniv : integrableExpSet Y P = univ := eq_univ_of_forall hΛ
  exact ⟨_, ldevRate_eq_of_deriv (by simp [huniv]) hθ⟩

/-- **Theorem (Cramér's theorem).** Let `X_1, X_2, …` be i.i.d. real random variables with a
cumulant generating function `Λ` that is finite on all of `ℝ`, the mean `m` and the rate function
`I`. Let `S_n = X_1 + ⋯ + X_n`. 1. The laws of `S_n/n` satisfy the large deviation principle with
the rate function `I`. 2. For each `x ≥ m` with `P(X_1 ≥ x) > 0`,
`(1/n) log P(S_n ≥ nx) → -I(x)`. In Lean: the variables are `X 0, X 1, …`. -/
@[book "thm:ldev-cramer"]
theorem ldev_cramer [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hΛ : ∀ θ, ldevCumulant (X 0) P θ < ⊤) :
    ldevPrinciple (fun n => P.map fun ω => (∑ i ∈ Finset.range n, X i ω) / n)
      (ldevRate (X 0) P) ∧
    ∀ x, ∫ ω, X 0 ω ∂P ≤ x → 0 < P {ω | x ≤ X 0 ω} →
      Tendsto (fun n : ℕ => ENNReal.log (P {ω | n * x ≤ ∑ i ∈ Finset.range n, X i ω}) /
        (n : EReal)) atTop (𝓝 (-ldevRate (X 0) P x)) := by
  have hD : ∀ θ, θ ∈ integrableExpSet (X 0) P := fun θ => by
    rw [← ldevDomain_eq (hX 0).aemeasurable]
    exact hΛ θ
  have huniv : integrableExpSet (X 0) P = univ := eq_univ_of_forall hD
  have hi : Integrable (X 0) P := integrable_of_mem_interior_integrableExpSet (by simp [huniv])
  have hSm : ∀ n : ℕ, Measurable fun ω => (∑ i ∈ Finset.range n, X i ω) / n := fun n =>
    (Finset.measurable_sum _ fun i _ => hX i).div_const _
  refine ⟨⟨ldevRate_lowerSemicontinuous (hX 0).aemeasurable, ldevRate_nonneg, fun F hF => ?_,
    fun G hG => ?_⟩, fun x hx hpos => ?_⟩
  · refine ldev_limsup_le (C := fun _ => 2) (fun _ => two_pos)
      (tendsto_const_div_atTop_nhds_zero_nat _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Measure.map_apply (hSm n) hF.measurableSet]
    have h1 := ldev_upper_closed hX hind hid hi hn hF
    change P {ω | (∑ i ∈ Finset.range n, X i ω) / n ∈ F} ≤ _
    simpa using h1
  · refine EReal.neg_le_of_neg_le (le_iInf₂ fun x hx => EReal.neg_le_of_neg_le ?_)
    simp_rw [Measure.map_apply (hSm _) hG.measurableSet]
    exact ldev_lower_point hX hind hid hD (hG.mem_nhds hx)
  · refine tendsto_of_le_liminf_of_limsup_le ?_ ?_ (by isBoundedDefault) (by isBoundedDefault)
    · have hatom : ∀ᶠ n : ℕ in atTop, P {ω | ∑ i ∈ Finset.range n, X i ω = n * x} ≤
          P {ω | n * x ≤ ∑ i ∈ Finset.range n, X i ω} :=
        Eventually.of_forall fun n => measure_mono fun ω hω => le_of_eq (Eq.symm hω)
      by_cases h1 : P {ω | x < X 0 ω} = 0
      · refine le_trans ?_ (ldev_atom_liminf hX hind hid hatom)
        refine EReal.neg_le_of_neg_le (ldev_neg_log_atom_le (hX 0) one_ne_zero ?_)
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with ω hω
        have h2 : X 0 ω ≤ x := not_lt.1 hω
        linarith
      have h2 : P {ω | X 0 ω < x} ≠ 0 := fun h2 => by
        have hge : 0 ≤ᵐ[P] fun ω => X 0 ω - x := by
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with ω hω
          have h3 : x ≤ X 0 ω := not_lt.1 hω
          exact sub_nonneg.2 h3
        have hint : ∫ ω, (X 0 ω - x) ∂P = 0 := by
          refine le_antisymm ?_ (integral_nonneg_of_ae hge)
          rw [integral_sub hi (integrable_const x)]
          simpa using hx
        have h3 := (integral_eq_zero_iff_of_nonneg_ae hge (hi.sub (integrable_const x))).1 hint
        refine h1 (measure_eq_zero_iff_ae_notMem.2 ?_)
        filter_upwards [h3] with ω hω
        have h4 : X 0 ω - x = 0 := hω
        exact not_lt.2 (sub_eq_zero.1 h4).le
      obtain ⟨y₀, hy₀, h3⟩ : ∃ y₀ > x, P {ω | y₀ < X 0 ω} ≠ 0 := by
        by_contra hcon
        push Not at hcon
        refine h1 (measure_mono_null (t := ⋃ n : ℕ, {ω | x + 1 / (n + 1) < X 0 ω})
          (fun ω hω => ?_) (measure_iUnion_null fun n =>
            hcon _ (lt_add_of_pos_right x Nat.one_div_pos_of_nat)))
        have hω' : x < X 0 ω := hω
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hω')
        exact mem_iUnion.2 ⟨n, by change x + 1 / ((n : ℝ) + 1) < X 0 ω; linarith⟩
      have h4 : P {ω | X 0 ω < y₀} ≠ 0 := fun h5 =>
        h2 (measure_mono_null (fun ω (hω : X 0 ω < x) => hω.trans hy₀) h5)
      obtain ⟨a, ha⟩ := ldev_rate_ne_top hD h1 h2
      obtain ⟨b, hb⟩ := ldev_rate_ne_top hD h3 h4
      have hy : ∀ y > x, -ldevRate (X 0) P y ≤ liminf (fun n : ℕ => ENNReal.log
          (P {ω | n * x ≤ ∑ i ∈ Finset.range n, X i ω}) / (n : EReal)) atTop := fun y hy => by
        refine (ldev_lower_point hX hind hid hD (Ioi_mem_nhds hy)).trans (liminf_le_liminf ?_)
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        refine EReal.div_le_div_right_of_nonneg (by exact_mod_cast Nat.zero_le n)
          (ENNReal.log_monotone (measure_mono fun ω hω => ?_))
        have h5 : x < (∑ i ∈ Finset.range n, X i ω) / n := hω
        rw [lt_div_iff₀ hn0] at h5
        change (n : ℝ) * x ≤ _
        linarith
      refine EReal.neg_le_of_neg_le ?_
      have hlim : Tendsto (fun t : ℝ => (((1 - t) * a + t * b : ℝ) : EReal)) (𝓝[>] 0)
          (𝓝 (((1 - 0) * a + 0 * b : ℝ) : EReal)) :=
        (continuous_coe_real_ereal.comp (by fun_prop :
          Continuous fun t : ℝ => (1 - t) * a + t * b)).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
      have ha' : ldevRate (X 0) P x = (((1 - 0) * a + 0 * b : ℝ) : EReal) := by
        rw [ha]
        congr 1
        ring
      rw [ha']
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have h6 := ldevRate_convex (P := P) (hX 0).aemeasurable ht.1 ht.2 y₀ x
      rw [ha, hb, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at h6
      refine (EReal.neg_le_of_neg_le (hy (t * y₀ + (1 - t) * x) ?_)).trans (h6.trans_eq ?_)
      · nlinarith [mul_pos ht.1 (sub_pos.2 hy₀)]
      · congr 1
        ring
    · refine ldev_limsup_le (C := fun _ => 1) (fun _ => one_pos) (by simp) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simpa using ldev_upper_ge hX hind hid hi hn hx

end Cramer

section Importance

/-- **Proposition (the error of the tilted estimate).** Let `Λ` be finite near `θ ≥ 0`, let
`x = Λ'(θ)`, let `A = {S_n ≥ nx}` and let `p = P(A) > 0`. The record `R = W 1_A` under `P_θ`, with
the weight `W = e^{-θS_n + nΛ(θ)}`, has the mean `p` and `Var_θ(R)/p² ≤ e^{-nI(x)}/p - 1`. The mean
of `N` independent records has the relative standard deviation `√(Var_θ(R)/N)/p`. In Lean: the
records are any independent variables on a probability space with the law of `R` under `P_θ`. -/
@[book "prop:ldev-importance"]
theorem ldev_importance [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hlaw : ∀ i, P.map (X i) = μ) {θ x : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ∈ interior (ldevDomain id μ))
    (hx : deriv (fun t => (ldevCumulant id μ t).toReal) θ = x) {A : Set Ω}
    (hA : A = {ω | n * x ≤ ∑ i, X i ω}) (hp : 0 < P.real A) {R : Ω → ℝ}
    (hR : R = fun ω => Real.exp (-θ * ∑ i, X i ω + n * (ldevCumulant id μ θ).toReal) *
      A.indicator 1 ω) :
    ∫ ω, R ω ∂(ldevSampleTilt P X μ θ) = P.real A ∧
    variance R (ldevSampleTilt P X μ θ) / P.real A ^ 2 ≤
      Real.exp (-n * (ldevRate id μ x).toReal) / P.real A - 1 ∧
    ∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω'), IsProbabilityMeasure P' →
      ∀ (N : ℕ) (R' : Fin N → Ω' → ℝ), 1 ≤ N → iIndepFun R' P' →
      (∀ j, IdentDistrib (R' j) R P' (ldevSampleTilt P X μ θ)) →
      ∫ ω, (∑ j, R' j ω) / N ∂P' = P.real A ∧
      √(variance (fun ω => (∑ j, R' j ω) / N) P') / ∫ ω, (∑ j, R' j ω) / N ∂P' =
        √(variance R (ldevSampleTilt P X μ θ) / N) / P.real A := by
  rw [ldevDomain_eq aemeasurable_id] at hθ
  have h := interior_subset hθ
  obtain ⟨hQ, -, -⟩ := ldevSampleTilt_spec hX hind hlaw h
  rw [(ldev_toReal_eventuallyEq hθ).deriv_eq] at hx
  have hI : (ldevRate id μ x).toReal = θ * x - cgf id μ θ := by
    rw [ldevRate_eq_of_deriv hθ hx, EReal.toReal_coe]
  have hΛ := ldev_toReal_of_mem h
  set Q := ldevSampleTilt P X μ θ with hQdef
  have hSm : Measurable fun ω => ∑ i, X i ω := Finset.measurable_sum _ fun i _ => hX i
  have hAm : MeasurableSet A := by
    rw [hA]
    exact measurableSet_le measurable_const hSm
  have hRm : Measurable R := by
    rw [hR]
    exact (by fun_prop : Measurable fun ω => Real.exp (-θ * ∑ i, X i ω +
      n * (ldevCumulant id μ θ).toReal)).mul (measurable_one.indicator hAm)
  have hR0 : ∀ ω, 0 ≤ R ω := fun ω => by
    rw [hR]
    exact mul_nonneg (Real.exp_pos _).le (indicator_nonneg (fun _ _ => zero_le_one) ω)
  set B := Real.exp (-n * (ldevRate id μ x).toReal) with hB
  have hRB : ∀ ω, R ω ≤ B := fun ω => by
    rw [hR]
    by_cases hω : ω ∈ A
    · have h1 : (n : ℝ) * x ≤ ∑ i, X i ω := by
        rw [hA] at hω
        exact hω
      simp only [indicator_of_mem hω, Pi.one_apply, mul_one]
      rw [hB, hI, hΛ]
      refine Real.exp_le_exp.2 ?_
      have h2 := mul_le_mul_of_nonneg_left h1 hθ0
      linarith
    · simp only [indicator_of_notMem hω, mul_zero]
      exact (Real.exp_pos _).le
  have hmean : ∫ ω, R ω ∂Q = P.real A := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hR0) hRm.aestronglyMeasurable,
      measureReal_def]
    congr 1
    rw [← lintegral_indicator_one hAm,
      ← ldevSampleTilt_lintegral hX μ θ (measurable_one.indicator hAm)]
    refine lintegral_congr fun ω => ?_
    rw [hR]
    by_cases hω : ω ∈ A
    · simp [indicator_of_mem hω]
    · simp [indicator_of_notMem hω]
  have hRL : MemLp R 2 Q := MemLp.of_bound hRm.aestronglyMeasurable B
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hR0 ω)]
      exact hRB ω)
  have hRi : Integrable R Q := hRL.integrable one_le_two
  refine ⟨hmean, ?_, fun Ω' _ P' _ N R' hN hind' hid' => ?_⟩
  · have h1 : ∫ ω, R ω ^ 2 ∂Q ≤ B * P.real A := by
      rw [← hmean, ← integral_const_mul]
      refine integral_mono hRL.integrable_sq (hRi.const_mul B) fun ω => ?_
      change R ω ^ 2 ≤ B * R ω
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hRB ω) (hR0 ω)
    have h2 : variance R Q = ∫ ω, R ω ^ 2 ∂Q - P.real A ^ 2 := by
      rw [variance_eq_sub hRL, hmean]
      rfl
    rw [h2, sub_div, div_self (pow_pos hp 2).ne']
    refine sub_le_sub_right ?_ 1
    rw [div_le_div_iff₀ (pow_pos hp 2) hp]
    nlinarith [mul_le_mul_of_nonneg_right h1 hp.le]
  · have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hN)
    have hL : ∀ j, MemLp (R' j) 2 P' := fun j => (hid' j).memLp_iff.2 hRL
    have hm : ∫ ω, (∑ j, R' j ω) / N ∂P' = P.real A := by
      rw [integral_div, integral_finsetSum _ fun j _ => (hL j).integrable one_le_two]
      simp_rw [fun j => (hid' j).integral_eq, hmean]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hN0]
    refine ⟨hm, ?_⟩
    rw [hm]
    congr 2
    have h3 : (fun ω => (∑ j, R' j ω) / N) = fun ω => (N : ℝ)⁻¹ * (∑ j, R' j) ω := by
      funext ω
      rw [Finset.sum_apply, div_eq_inv_mul]
    rw [h3, variance_const_mul, IndepFun.variance_sum (fun j _ => hL j)
      fun i _ j _ hij => hind'.indepFun hij]
    simp_rw [fun j => (hid' j).variance_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

end Importance

end Math3.P3
