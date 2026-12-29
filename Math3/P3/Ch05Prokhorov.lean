/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.PiNat
import Math3.P3.Ch02ExpectationIntegral
import Math3.P3.Ch05WeakConvergence

/-!
# P3 Chapter 5: Tight families, representations and distances

This module states and proves results of Chapter 5 of the volume P3.

* Tight families of laws, and Prokhorov's theorem in both directions.
* A tight sequence of laws on the line, and the subsequence criterion.
* Skorokhod's representation theorem on a Polish space. The proof codes a point by the open sets
  of a countable base with null boundaries, and applies the representation on the line.
* The means of uniformly integrable variables, and Slutsky's lemma.
* The Lévy distance and the Lévy-Prokhorov distance: both are metrics for weak convergence, and
  the laws on a Polish space form a Polish space.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction

section Tight

variable {S : Type*} [MetricSpace S] [MeasurableSpace S]

/-- **Definition (tight family).** A family `Π` of laws on a metric space `S` is tight if for
each `ε > 0` there is a compact set `K ⊆ S` with `μ(K) > 1 - ε` for all `μ ∈ Π`.

In Lean: the family is a set `M` of measures. -/
@[book "def:wconv-tight"]
def wconvTight (M : Set (Measure S)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set S, IsCompact K ∧ ∀ μ ∈ M, 1 - ε < μ.real K

/-- A family of laws is relatively compact if each sequence in it has a subsequence that converges
weakly to a law. -/
def wconvRelCompact (M : Set (Measure S)) : Prop :=
  ∀ μs : ℕ → Measure S, (∀ n, μs n ∈ M) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ μ : Measure S, IsProbabilityMeasure μ ∧ wconvWeak (μs ∘ φ) μ

/-- For laws, the tightness of the chapter is Mathlib's `IsTightMeasureSet`. -/
theorem wconvTight_iff [BorelSpace S] {M : Set (Measure S)}
    (hM : ∀ μ ∈ M, IsProbabilityMeasure μ) : wconvTight M ↔ IsTightMeasureSet M := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  constructor
  · intro h ε hε
    by_cases htop : ε = ∞
    · exact ⟨∅, isCompact_empty, fun μ _ => htop ▸ le_top⟩
    obtain ⟨K, hK, h1⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' htop)
    refine ⟨K, hK, fun μ hμ => ?_⟩
    have := hM μ hμ
    have h2 := h1 μ hμ
    have h3 := probReal_compl_eq_one_sub (μ := μ) hK.isClosed.measurableSet
    rw [← ofReal_measureReal (measure_ne_top _ _), h3]
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq (ENNReal.ofReal_toReal htop)
  · intro h ε hε
    obtain ⟨K, hK, h1⟩ := h (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε))
    refine ⟨K, hK, fun μ hμ => ?_⟩
    have := hM μ hμ
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1 μ hμ)
    rw [ENNReal.toReal_ofReal (half_pos hε).le, ← measureReal_def,
      probReal_compl_eq_one_sub hK.isClosed.measurableSet] at h2
    linarith

/-- A tight family of laws on a metric space is relatively compact. The proof restricts the laws
to a union of countably many compact sets, which is separable. -/
theorem wconvRelCompact_of_tight [BorelSpace S] {M : Set (Measure S)}
    (hM : ∀ μ ∈ M, IsProbabilityMeasure μ) (h : wconvTight M) : wconvRelCompact M := by
  intro μs hμs
  have hp : ∀ n, IsProbabilityMeasure (μs n) := fun n => hM _ (hμs n)
  have ht := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ((wconvTight_iff hM).1 h)
  choose K hK hKM using fun m : ℕ => ht ((m : ℝ≥0∞) + 1)⁻¹
    (ENNReal.inv_pos.2 (by finiteness))
  let T : Set S := ⋃ m, K m
  have hTm : MeasurableSet T := MeasurableSet.iUnion fun m => (hK m).isClosed.measurableSet
  have hsep : IsSeparable T := IsSeparable.iUnion fun m => (hK m).isSeparable
  have : SeparableSpace T := hsep.separableSpace
  have hlim : ∀ c : ℝ≥0∞, (∀ m : ℕ, c ≤ ((m : ℝ≥0∞) + 1)⁻¹) → c = 0 := fun c hc => by
    by_contra h0
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt h0
    refine absurd (hc m) (not_le.2 (lt_of_le_of_lt ?_ hm))
    exact ENNReal.inv_le_inv.2 (le_self_add)
  have hT0 : ∀ n, μs n Tᶜ = 0 := fun n => hlim _ fun m =>
    (measure_mono (compl_subset_compl.2 (subset_iUnion K m))).trans (hKM m _ (hμs n))
  have hae : ∀ n, ∀ᵐ x ∂μs n, x ∈ T := fun n => by
    rw [ae_iff]
    exact hT0 n
  let ν : ℕ → Measure T := fun n => (μs n).comap Subtype.val
  have hνmap : ∀ n, (ν n).map Subtype.val = μs n := fun n => by
    rw [map_comap_subtype_coe hTm, Measure.restrict_eq_self_of_ae_mem (hae n)]
  have hνp : ∀ n, IsProbabilityMeasure (ν n) := fun n => ⟨by
    have h1 : (ν n).map Subtype.val univ = 1 := by
      rw [hνmap n]
      exact measure_univ
    rwa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at h1⟩
  let ρ : ℕ → ProbabilityMeasure T := fun n => ⟨ν n, hνp n⟩
  have hρt : IsTightMeasureSet {((μ : ProbabilityMeasure T) : Measure T) | μ ∈ range ρ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    refine ⟨Subtype.val ⁻¹' K m, ?_, ?_⟩
    · rw [Subtype.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_right.2 (subset_iUnion K m)]
      exact hK m
    · rintro - ⟨-, ⟨n, rfl⟩, rfl⟩
      have h1 : ν n (Subtype.val ⁻¹' (K m)ᶜ) = μs n (K m)ᶜ := by
        rw [← Measure.map_apply measurable_subtype_coe (hK m).isClosed.measurableSet.compl,
          hνmap n]
      calc ν n (Subtype.val ⁻¹' K m)ᶜ = μs n (K m)ᶜ := h1
        _ ≤ ((m : ℝ≥0∞) + 1)⁻¹ := hKM m _ (hμs n)
        _ ≤ (m : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
        _ ≤ ε := hm.le
  obtain ⟨ρ', -, φ, hφ, hlimρ⟩ := (isCompact_closure_of_isTightMeasureSet hρt).tendsto_subseq
    fun n => subset_closure (mem_range_self n)
  refine ⟨φ, hφ, (ρ' : Measure T).map Subtype.val,
    inferInstance, fun f => ?_⟩
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlimρ
    (f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩)
  have e : ∀ κ : Measure T, ∫ x, f x ∂κ.map Subtype.val =
      ∫ x, f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩ x ∂κ := fun κ =>
    integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable
  rw [e]
  refine h1.congr fun k => ?_
  rw [Function.comp_apply, Function.comp_apply, ← hνmap (φ k), e]
  rfl

/-- A set of laws on a Polish space with a compact closure is tight. -/
theorem wconv_tight_of_compact {T : Type*} [TopologicalSpace T] [PolishSpace T]
    [MeasurableSpace T] [BorelSpace T] {A : Set (ProbabilityMeasure T)}
    (hA : IsCompact (closure A)) :
    IsTightMeasureSet {((μ : ProbabilityMeasure T) : Measure T) | μ ∈ A} := by
  let := upgradeIsCompletelyMetrizable T
  exact isTightMeasureSet_of_isCompact_closure hA

/-- In a metrizable space, a set in which each sequence has a convergent subsequence has a compact
closure. -/
theorem wconv_isCompact_closure {T : Type*} [TopologicalSpace T] [MetrizableSpace T] {A : Set T}
    (hA : ∀ x : ℕ → T, (∀ n, x n ∈ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a, Tendsto (x ∘ φ) atTop (𝓝 a)) :
    IsCompact (closure A) := by
  let := metrizableSpaceMetric T
  refine _root_.isCompact_iff_isSeqCompact.2 fun x hx => ?_
  choose y hy hxy using fun n : ℕ =>
    Metric.mem_closure_iff.1 (hx n) (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨φ, hφ, a, ha⟩ := hA y hy
  have h0 : Tendsto (fun n => dist (x (φ n)) (y (φ n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (hxy (φ n)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  refine ⟨a, mem_closure_of_tendsto ha (Eventually.of_forall fun n => hy (φ n)), φ, hφ, ?_⟩
  exact (tendsto_iff_of_dist h0).2 ha

/-- **Theorem (Prokhorov's theorem).** Let `Π` be a family of laws on a metric space `S`. 1. If
`Π` is tight, then `Π` is relatively compact. 2. If `S` is a Polish space and `Π` is relatively
compact, then `Π` is tight.

In Lean: the family is a set `M` of measures, and each of its members is a law. -/
@[book "thm:wconv-prokhorov"]
theorem wconv_prokhorov [BorelSpace S] {M : Set (Measure S)}
    (hM : ∀ μ ∈ M, IsProbabilityMeasure μ) :
    (wconvTight M → wconvRelCompact M) ∧ (PolishSpace S → wconvRelCompact M → wconvTight M) := by
  refine ⟨wconvRelCompact_of_tight hM, fun _ h => (wconvTight_iff hM).2 ?_⟩
  let A : Set (ProbabilityMeasure S) := {ν | (ν : Measure S) ∈ M}
  have hA : IsCompact (closure A) := by
    refine wconv_isCompact_closure fun x hx => ?_
    obtain ⟨φ, hφ, μ, hμ, hw⟩ := h (fun n => (x n : Measure S)) hx
    exact ⟨φ, hφ, ⟨μ, hμ⟩, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hw⟩
  have h1 := wconv_tight_of_compact hA
  have h2 : {((μ : ProbabilityMeasure S) : Measure S) | μ ∈ A} = M := by
    ext μ
    constructor
    · rintro ⟨ν, hν, rfl⟩
      exact hν
    · intro hμ
      exact ⟨⟨μ, hM μ hμ⟩, hμ, rfl⟩
  rwa [h2] at h1

/-- **Proposition (tightness on the line).** Let `μ_n` be a tight sequence of laws on `ℝ`. Then a
subsequence converges weakly to a law. Moreover, if every subsequence that converges weakly at all
has the same limit `μ`, then `μ_n ⇒ μ`. -/
@[book "prop:wconv-tight-real"]
theorem wconv_tight_real {μs : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μs n)]
    (h : wconvTight (range μs)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ wconvWeak (μs ∘ φ) μ) ∧
    ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
      (∀ (φ : ℕ → ℕ) (ν : Measure ℝ), StrictMono φ → IsProbabilityMeasure ν →
        wconvWeak (μs ∘ φ) ν → ν = μ) → wconvWeak μs μ := by
  have hM : ∀ μ ∈ range μs, IsProbabilityMeasure μ := by
    rintro - ⟨n, rfl⟩
    infer_instance
  have hrel := wconvRelCompact_of_tight hM h
  refine ⟨hrel μs fun n => mem_range_self n, fun μ _ huniq f => ?_⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, hψ, hψ'⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨φ, hφ, ν, hν, hw⟩ := hrel (μs ∘ (ns ∘ ψ)) fun n => mem_range_self _
  have h1 : ν = μ := huniq ((ns ∘ ψ) ∘ φ) ν (hψ'.comp hφ) hν hw
  exact ⟨ψ ∘ φ, h1 ▸ hw f⟩

end Tight

section Skorokhod

variable {S : Type*} [MetricSpace S] [MeasurableSpace S]

/-- A separable metric space with a law `μ` has a countable base of open sets whose boundaries
have the mass `0`. -/
theorem wconv_exists_null_base [BorelSpace S] [SeparableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] :
    ∃ B : ℕ → Set S, (∀ k, IsOpen (B k)) ∧ (∀ k, μ (frontier (B k)) = 0) ∧
      ∀ x, ∀ U ∈ 𝓝 x, ∃ k, x ∈ B k ∧ B k ⊆ U := by
  have := nonempty_of_isProbabilityMeasure μ
  choose r hr hr0 using fun p : ℕ × ℕ => exists_null_frontier_thickening μ {denseSeq S p.1}
    (show 1 / ((p.2 : ℝ) + 1 + 1) < 1 / ((p.2 : ℝ) + 1) from
      one_div_lt_one_div_of_lt (by positivity) (lt_add_one _))
  refine ⟨fun k => Metric.thickening (r k.unpair) {denseSeq S k.unpair.1},
    fun k => Metric.isOpen_thickening, fun k => hr0 _, fun x U hU => ?_⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨i, hi⟩ := (denseRange_denseSeq S).exists_dist_lt x
    (show 0 < 1 / ((m : ℝ) + 1 + 1) by positivity)
  have h1 := hr (i, m)
  refine ⟨Nat.pair i m, ?_, ?_⟩
  · simp only [Nat.unpair_pair, Metric.thickening_singleton, Metric.mem_ball]
    exact hi.trans h1.1
  · simp only [Nat.unpair_pair, Metric.thickening_singleton]
    intro y hy
    refine hεU ?_
    rw [Metric.mem_ball] at hy ⊢
    have h2 := dist_triangle_right y x (denseSeq S i)
    have h3 : r (i, m) < 1 / ((m : ℝ) + 1) := h1.2
    have h4 : dist x (denseSeq S i) < r (i, m) := hi.trans h1.1
    linarith

/-- A Borel map from a separable metric space to the line that is continuous outside a null set,
and whose inverse on its range is continuous. -/
theorem wconv_exists_code [BorelSpace S] [SeparableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] :
    ∃ h : S → ℝ, Measurable h ∧ Function.Injective h ∧ μ {x | ¬ ContinuousAt h x} = 0 ∧
      ∀ (x : ℕ → S) (a : S), Tendsto (fun n => h (x n)) atTop (𝓝 (h a)) →
        Tendsto x atTop (𝓝 a) := by
  classical
  obtain ⟨B, hBo, hB0, hB⟩ := wconv_exists_null_base μ
  let e : (ℕ → Bool) → ℝ := fun a => (cantorSetHomeomorphNatToBool.symm a : ℝ)
  have he : IsEmbedding e :=
    IsEmbedding.subtypeVal.comp cantorSetHomeomorphNatToBool.symm.isEmbedding
  let c : S → ℕ → Bool := fun x k => if x ∈ B k then true else false
  have hinv : ∀ (x : ℕ → S) (a : S), Tendsto (fun n => e (c (x n))) atTop (𝓝 (e (c a))) →
      Tendsto x atTop (𝓝 a) := fun x a hx => by
    have h1 : Tendsto (fun n => c (x n)) atTop (𝓝 (c a)) := he.tendsto_nhds_iff.2 hx
    refine fun U hU => ?_
    obtain ⟨k, hak, hkU⟩ := hB a U hU
    have h2 : ∀ᶠ n in atTop, c (x n) k = c a k :=
      ((continuous_apply k).tendsto (c a)).comp h1 (mem_nhds_discrete.2 rfl :
        {b | b = c a k} ∈ 𝓝 (c a k))
    refine mem_map.2 ?_
    filter_upwards [h2] with n hn
    refine hkU ?_
    by_contra hcon
    simp only [c, ite_eq_left hak, ite_eq_right hcon] at hn
    exact Bool.false_ne_true hn
  refine ⟨fun x => e (c x), ?_, ?_, ?_, hinv⟩
  · exact he.continuous.measurable.comp (measurable_pi_iff.2 fun k =>
      Measurable.ite (hBo k).measurableSet measurable_const measurable_const)
  · intro x y hxy
    have h1 : Tendsto (fun _ : ℕ => x) atTop (𝓝 y) :=
      hinv (fun _ => x) y (by simpa only [hxy] using tendsto_const_nhds)
    exact tendsto_nhds_unique tendsto_const_nhds h1
  · refine measure_mono_null ?_ (measure_iUnion_null hB0)
    intro x hx
    by_contra hcon
    rw [mem_iUnion, not_exists] at hcon
    refine hx (he.continuous.continuousAt.comp (continuousAt_pi.2 fun k => ?_))
    by_cases hxk : x ∈ B k
    · refine (continuousAt_const (y := true)).congr ?_
      filter_upwards [(hBo k).mem_nhds hxk] with y hy
      exact (ite_eq_left hy).symm
    · have hxc : x ∉ closure (B k) := fun hcl =>
        hcon k (by rw [(hBo k).frontier_eq]; exact ⟨hcl, hxk⟩)
      refine (continuousAt_const (y := false)).congr ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with y hy
      exact (ite_eq_right fun h => hy (subset_closure h)).symm

/-- **Theorem (Skorokhod's representation theorem).** Let `S` be a Polish space, and let
`μ_n ⇒ μ` be laws on `S`. There are a probability space and random elements `X_n` and `X` of `S`
on it, such that `X_n` has the law `μ_n`, `X` has the law `μ`, and `X_n → X` almost surely.

In Lean: the limit `X` is `Z`. -/
@[book "thm:wconv-skorokhod"]
theorem wconv_skorokhod [BorelSpace S] [PolishSpace S] {μs : ℕ → Measure S}
    [∀ n, IsProbabilityMeasure (μs n)] {μ : Measure S} [IsProbabilityMeasure μ]
    (hw : wconvWeak μs μ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → S) (Z : Ω → S),
      IsProbabilityMeasure P ∧ (∀ n, Measurable (X n)) ∧ Measurable Z ∧
      (∀ n, P.map (X n) = μs n) ∧ P.map Z = μ ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)) := by
  obtain ⟨h, hm, hinj, hD, hinv⟩ := wconv_exists_code μ
  have hemb : MeasurableEmbedding h := hm.measurableEmbedding hinj
  have hne := nonempty_of_isProbabilityMeasure μ
  obtain ⟨g, hg, hgh⟩ := hemb.exists_measurable_extend measurable_id fun _ => hne
  have hgh' : ∀ x, g (h x) = x := fun x => congrFun hgh x
  have hpm : ∀ ν : Measure S, IsProbabilityMeasure ν → IsProbabilityMeasure (ν.map h) :=
    fun ν _ => inferInstance
  have hp1 : ∀ n, IsProbabilityMeasure ((μs n).map h) := fun n => hpm _ inferInstance
  have hp2 := hpm μ inferInstance
  obtain ⟨-, -, -, hae⟩ := wconv_skorokhod_real (wconv_mapping_law hm hw hD)
  let Q : Measure S → ℝ → ℝ := fun ν => P1.rvQuantile (ProbabilityTheory.cdf (ν.map h))
  have hQm : ∀ ν : Measure S, IsProbabilityMeasure ν → Measurable (Q ν) := fun ν hν => by
    have := hpm ν hν
    exact P1.rvQuantile_measurable (pspace_cdfLike _)
  have hQl : ∀ ν : Measure S, IsProbabilityMeasure ν →
      (volume.restrict (Ioo (0 : ℝ) 1)).map (Q ν) = ν.map h := fun ν hν => by
    have := hpm ν hν
    exact wconv_map_quantile _
  have hlaw : ∀ ν : Measure S, IsProbabilityMeasure ν →
      (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u => g (Q ν u)) = ν := fun ν hν => by
    have h1 : (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u => g (Q ν u)) =
        ((volume.restrict (Ioo (0 : ℝ) 1)).map (Q ν)).map g := (Measure.map_map hg (hQm ν hν)).symm
    rw [h1, hQl ν hν, Measure.map_map hg hm, hgh, Measure.map_id]
  have hran : ∀ ν : Measure S, IsProbabilityMeasure ν →
      ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), h (g (Q ν u)) = Q ν u := fun ν hν => by
    have h1 : ∀ᵐ y ∂(volume.restrict (Ioo (0 : ℝ) 1)).map (Q ν), h (g y) = y := by
      rw [hQl ν hν]
      refine (ae_map_iff hm.aemeasurable (measurableSet_eq_fun (hm.comp hg) measurable_id)).2 ?_
      exact ae_of_all _ fun x => congrArg h (hgh' x)
    exact ae_of_ae_map (hQm ν hν).aemeasurable h1
  refine ⟨ℝ, inferInstance, volume.restrict (Ioo 0 1), fun n u => g (Q (μs n) u),
    fun u => g (Q μ u), ⟨by simp⟩, fun n => hg.comp (hQm _ inferInstance),
    hg.comp (hQm _ inferInstance), fun n => hlaw _ inferInstance, hlaw _ inferInstance, ?_⟩
  filter_upwards [hae, hran μ inferInstance,
    ae_all_iff.2 fun n => hran (μs n) inferInstance] with u h1 h2 h3
  refine hinv _ _ ?_
  simp only [h2, h3]
  exact h1

end Skorokhod

section Means

/-- The tail mean depends only on the law. -/
theorem wconv_tailMean_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X : Ω → ℝ}
    (hX : Measurable X) (K : ℝ) : pexpTailMean P X K = pexpTailMean (P.map X) id K := by
  have hm : Measurable fun x : ℝ => {x : ℝ | K < |x|}.indicator (fun x => ‖x‖ₑ) x :=
    measurable_eNorm.indicator (measurableSet_lt measurable_const measurable_norm)
  exact (lintegral_map hm hX).symm

/-- A family of variables on different spaces is uniformly integrable when
`sup_n E[|X_n| 1{|X_n| > K}] → 0` as `K → ∞`. -/
def wconvUnifIntegrable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (X : ∀ n, Ω n → ℝ) : Prop :=
  Tendsto (fun K : ℝ => ⨆ n, pexpTailMean (P n) (X n) K) atTop (𝓝 0)

/-- **Proposition (means converge under uniform integrability).** Let `X_n ⇒ X` be random
variables, perhaps on different spaces, and let the family `(X_n)` be uniformly integrable. Then
`X` is integrable and `E[X_n] → E[X]`.

In Lean: the limit `X` is `Z`. -/
@[book "prop:wconv-ui-means"]
theorem wconv_ui_means {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*}
    [MeasurableSpace Ω'] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → ℝ} (hX : ∀ n, Measurable (X n)) {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : Measurable Z) (hw : wconvInLaw P X P' Z) (hU : wconvUnifIntegrable P X) :
    Integrable Z P' ∧ Tendsto (fun n => ∫ ω, X n ω ∂P n) atTop (𝓝 (∫ ω, Z ω ∂P')) := by
  have hp1 : ∀ n, IsProbabilityMeasure ((P n).map (X n)) := fun n =>
    inferInstance
  have hp2 : IsProbabilityMeasure (P'.map Z) := inferInstance
  obtain ⟨hl1, hl2, -, hae⟩ := wconv_skorokhod_real hw
  set U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hUp : IsProbabilityMeasure U := ⟨by simp [U]⟩
  set Q : ℕ → ℝ → ℝ := fun n => P1.rvQuantile (ProbabilityTheory.cdf ((P n).map (X n)))
  set R : ℝ → ℝ := P1.rvQuantile (ProbabilityTheory.cdf (P'.map Z))
  have hQm : ∀ n, Measurable (Q n) := fun n => P1.rvQuantile_measurable (pspace_cdfLike _)
  have hRm : Measurable R := P1.rvQuantile_measurable (pspace_cdfLike _)
  have hUQ : pexpUnifIntegrable U Q := by
    refine hU.congr fun K => iSup_congr fun n => ?_
    rw [wconv_tailMean_map _ (hX n), wconv_tailMean_map _ (hQm n), hl1 n]
  have hI : ∀ n, Integrable (Q n) U := fun n => memLp_one_iff_integrable.1
    (((pexp_unifIntegrable_iff_uniformIntegrable
      fun n => (hQm n).aestronglyMeasurable).1 hUQ).memLp n)
  have hconv : TendstoInMeasure U Q atTop R :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hQm n).aestronglyMeasurable) hae
  obtain ⟨h1, h2⟩ := pexp_vitali hI hconv
  have hRi := (h1.1 hUQ).1
  constructor
  · have h3 : Integrable id (U.map R) :=
      (integrable_map_measure aestronglyMeasurable_id hRm.aemeasurable).2 hRi
    rw [hl2] at h3
    exact (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).1 h3
  · have e1 : ∀ n, ∫ u, Q n u ∂U = ∫ ω, X n ω ∂P n := fun n => by
      have a := integral_map (hQm n).aemeasurable (aestronglyMeasurable_id (μ := U.map (Q n)))
      have b := integral_map (hX n).aemeasurable
        (aestronglyMeasurable_id (μ := (P n).map (X n)))
      rw [hl1 n] at a
      exact a.symm.trans b
    have e2 : ∫ u, R u ∂U = ∫ ω, Z ω ∂P' := by
      have a := integral_map hRm.aemeasurable (aestronglyMeasurable_id (μ := U.map R))
      have b := integral_map hZ.aemeasurable (aestronglyMeasurable_id (μ := P'.map Z))
      rw [hl2] at a
      exact a.symm.trans b
    have h3 := h2 hUQ
    simp only [e1, e2] at h3
    exact h3

end Means

section Slutsky

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {X Y : ∀ n, Ω n → ℝ}
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ} {c : ℝ}

/-- The joint form of Slutsky's lemma: if `X_n ⇒ X` and `Y_n → c` in probability, then
`(X_n, Y_n) ⇒ (X, c)`. -/
theorem wconv_slutsky_joint (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hZ : Measurable Z) (hw : wconvInLaw P X P' Z)
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (P n).real {ω | ε < |Y n ω - c|}) atTop (𝓝 0)) :
    wconvInLaw P (fun n ω => (X n ω, Y n ω)) P' (fun ω => (Z ω, c)) := by
  have hXY : ∀ n, Measurable fun ω => (X n ω, Y n ω) := fun n => (hX n).prodMk (hY n)
  have hZc : Measurable fun ω => (Z ω, c) := hZ.prodMk measurable_const
  have hp1 : ∀ n, IsProbabilityMeasure ((P n).map fun ω => (X n ω, Y n ω)) := fun n =>
    inferInstance
  have hp2 : IsProbabilityMeasure (P'.map fun ω => (Z ω, c)) :=
    inferInstance
  refine ((wconv_portmanteau _ _).out 1 2).2 ?_
  rintro f ⟨C, hC⟩ ⟨K, hK⟩
  have hfm : Measurable f := hK.continuous.measurable
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (0, 0))
  have e1 : ∀ n, ∫ x, f x ∂(P n).map (fun ω => (X n ω, Y n ω)) = ∫ ω, f (X n ω, Y n ω) ∂P n :=
    fun n => integral_map (hXY n).aemeasurable hfm.aestronglyMeasurable
  have e2 : ∫ x, f x ∂P'.map (fun ω => (Z ω, c)) = ∫ ω, f (Z ω, c) ∂P' :=
    integral_map hZc.aemeasurable hfm.aestronglyMeasurable
  simp only [e1, e2]
  have h1 : Tendsto (fun n => ∫ ω, f (X n ω, c) ∂P n) atTop (𝓝 (∫ ω, f (Z ω, c) ∂P')) :=
    (wconvInLaw_iff hX hZ).1 hw (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => f (x, c)) (hK.continuous.comp (by fun_prop)) C fun x => hC (x, c))
  have hi1 : ∀ n, Integrable (fun ω => f (X n ω, Y n ω)) (P n) := fun n =>
    Integrable.of_bound (hfm.comp (hXY n)).aestronglyMeasurable C (ae_of_all _ fun ω => hC _)
  have hi2 : ∀ n, Integrable (fun ω => f (X n ω, c)) (P n) := fun n =>
    Integrable.of_bound (hfm.comp ((hX n).prodMk measurable_const)).aestronglyMeasurable C
      (ae_of_all _ fun ω => hC _)
  have hbound : ∀ (δ : ℝ), 0 < δ → ∀ n,
      |∫ ω, f (X n ω, Y n ω) ∂P n - ∫ ω, f (X n ω, c) ∂P n| ≤
        K * δ + 2 * C * (P n).real {ω | δ < |Y n ω - c|} := by
    intro δ hδ n
    have hs : MeasurableSet {ω | δ < |Y n ω - c|} :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((hY n).sub_const c))
    rw [← integral_sub (hi1 n) (hi2 n)]
    have hi3 : Integrable (fun ω => K * δ +
        {ω | δ < |Y n ω - c|}.indicator (fun _ => 2 * C) ω) (P n) :=
      (integrable_const _).add ((integrable_const _).indicator hs)
    refine (abs_integral_le_integral_abs).trans
      ((integral_mono ((hi1 n).sub (hi2 n)).abs hi3 fun ω => ?_).trans_eq ?_)
    · by_cases hω : δ < |Y n ω - c|
      · have h2 : {ω | δ < |Y n ω - c|}.indicator (fun _ => 2 * C) ω = 2 * C :=
          indicator_of_mem (s := {ω | δ < |Y n ω - c|}) hω _
        simp only [h2]
        have h3 := abs_sub (f (X n ω, Y n ω)) (f (X n ω, c))
        have h4 := hC (X n ω, Y n ω)
        have h5 := hC (X n ω, c)
        have h6 : 0 ≤ (K : ℝ) * δ := by positivity
        change |f (X n ω, Y n ω) - f (X n ω, c)| ≤ _
        linarith
      · have h2 : {ω | δ < |Y n ω - c|}.indicator (fun _ => 2 * C) ω = 0 :=
          indicator_of_notMem (s := {ω | δ < |Y n ω - c|}) hω _
        simp only [h2, add_zero]
        have h3 := hK.dist_le_mul (X n ω, Y n ω) (X n ω, c)
        have h4 : dist (X n ω, Y n ω) (X n ω, c) = |Y n ω - c| := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq]
          exact max_eq_right (abs_nonneg _)
        rw [Real.dist_eq, h4] at h3
        exact h3.trans (mul_le_mul_of_nonneg_left (not_lt.1 hω) K.2)
    · rw [integral_add (integrable_const _) ((integrable_const _).indicator hs),
        integral_const, integral_indicator hs, integral_const]
      simp [mul_comm]
  have h0 : Tendsto (fun n => ∫ ω, f (X n ω, Y n ω) ∂P n - ∫ ω, f (X n ω, c) ∂P n) atTop
      (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < ε / (2 * ((K : ℝ) + 1)) := by positivity
    have h2 : Tendsto (fun n => 2 * C *
        (P n).real {ω | ε / (2 * ((K : ℝ) + 1)) < |Y n ω - c|}) atTop (𝓝 0) := by
      simpa using (hc _ hδ).const_mul (2 * C)
    filter_upwards [h2.eventually_lt_const (half_pos hε)] with n hn
    rw [Real.dist_eq, sub_zero]
    have h3 := hbound _ hδ n
    have h4 : (K : ℝ) * (ε / (2 * ((K : ℝ) + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [K.2, hε.le]
    linarith
  simpa using h0.add h1

/-- **Theorem (Slutsky's lemma).** Let `X_n` and `Y_n` be random variables on one probability
space for each `n`. Let `X_n ⇒ X`, and let `Y_n → c` in probability for a constant `c`. Then
`(X_n, Y_n) ⇒ (X, c)` in `ℝ²`. In particular `X_n + Y_n ⇒ X + c`, `X_n Y_n ⇒ c X`, and
`X_n / Y_n ⇒ X / c` if `c ≠ 0`.

In Lean: `X_n` and `Y_n` live on `(Ω_n, P_n)`, the limit `X` is `Z`, and `x / 0 = 0`. -/
@[book "thm:wconv-slutsky"]
theorem wconv_slutsky (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hZ : Measurable Z) (hw : wconvInLaw P X P' Z)
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (P n).real {ω | ε < |Y n ω - c|}) atTop (𝓝 0)) :
    wconvInLaw P (fun n ω => (X n ω, Y n ω)) P' (fun ω => (Z ω, c)) ∧
    wconvInLaw P (fun n ω => X n ω + Y n ω) P' (fun ω => Z ω + c) ∧
    wconvInLaw P (fun n ω => X n ω * Y n ω) P' (fun ω => c * Z ω) ∧
    (c ≠ 0 → wconvInLaw P (fun n ω => X n ω / Y n ω) P' (fun ω => Z ω / c)) := by
  have hj := wconv_slutsky_joint hX hY hZ hw hc
  have hXY : ∀ n, Measurable fun ω => (X n ω, Y n ω) := fun n => (hX n).prodMk (hY n)
  have hZc : Measurable fun ω => (Z ω, c) := hZ.prodMk measurable_const
  have key : ∀ h : ℝ × ℝ → ℝ, Measurable h → (∀ x, ContinuousAt h (x, c)) →
      wconvInLaw P (fun n ω => h (X n ω, Y n ω)) P' (fun ω => h (Z ω, c)) := fun h hh hcont =>
    (wconv_mapping hh).2 Ω Ω' P _ P' _ inferInstance inferInstance hXY hZc hj (by simp [hcont])
  refine ⟨hj, key (fun p => p.1 + p.2) (by fun_prop) fun x => by fun_prop, ?_, fun hc0 => ?_⟩
  · have h1 := key (fun p => p.1 * p.2) (by fun_prop) fun x => by fun_prop
    simpa only [mul_comm] using h1
  · exact key (fun p => p.1 / p.2) (by fun_prop) fun x =>
      continuousAt_fst.div continuousAt_snd hc0

end Slutsky

section Levy

/-- **Definition (Lévy distance).** The Lévy distance of two distribution functions `F` and `G` on
`ℝ` is `L(F, G) = inf {ε > 0 : F(x - ε) - ε ≤ G(x) ≤ F(x + ε) + ε for all x ∈ ℝ}`. -/
@[book "def:wconv-levy-distance"]
noncomputable def wconvLevyDist (F G : ℝ → ℝ) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ ∀ x, F (x - ε) - ε ≤ G x ∧ G x ≤ F (x + ε) + ε}

variable {F G H : ℝ → ℝ}

theorem wconv_levy_one_mem (hF : P1.RvCdfLike F) (hG : P1.RvCdfLike G) :
    (1 : ℝ) ∈ {ε : ℝ | 0 < ε ∧ ∀ x, F (x - ε) - ε ≤ G x ∧ G x ≤ F (x + ε) + ε} :=
  ⟨one_pos, fun x => ⟨by linarith [hF.le_one (x - 1), hG.nonneg x],
    by linarith [hG.le_one x, hF.nonneg (x + 1)]⟩⟩

theorem wconv_levy_bddBelow (F G : ℝ → ℝ) :
    BddBelow {ε : ℝ | 0 < ε ∧ ∀ x, F (x - ε) - ε ≤ G x ∧ G x ≤ F (x + ε) + ε} :=
  ⟨0, fun _ h => h.1.le⟩

theorem wconvLevyDist_nonneg (F G : ℝ → ℝ) : 0 ≤ wconvLevyDist F G :=
  Real.sInf_nonneg fun _ h => h.1.le

/-- Each number above the Lévy distance satisfies the condition of the definition. -/
theorem wconv_levy_of_lt (hF : P1.RvCdfLike F) (hG : P1.RvCdfLike G) {ε : ℝ}
    (h : wconvLevyDist F G < ε) (x : ℝ) : F (x - ε) - ε ≤ G x ∧ G x ≤ F (x + ε) + ε := by
  obtain ⟨δ, ⟨-, hδ⟩, hlt⟩ := exists_lt_of_csInf_lt ⟨1, wconv_levy_one_mem hF hG⟩ h
  have h1 := hF.1 (show x - ε ≤ x - δ by linarith)
  have h2 := hF.1 (show x + δ ≤ x + ε by linarith)
  exact ⟨by linarith [(hδ x).1], by linarith [(hδ x).2]⟩

theorem wconvLevyDist_comm (F G : ℝ → ℝ) : wconvLevyDist F G = wconvLevyDist G F := by
  have h : ∀ F G : ℝ → ℝ, {ε : ℝ | 0 < ε ∧ ∀ x, F (x - ε) - ε ≤ G x ∧ G x ≤ F (x + ε) + ε} ⊆
      {ε : ℝ | 0 < ε ∧ ∀ x, G (x - ε) - ε ≤ F x ∧ F x ≤ G (x + ε) + ε} := by
    rintro F G ε ⟨h0, h⟩
    refine ⟨h0, fun x => ⟨?_, ?_⟩⟩
    · have h1 := (h (x - ε)).2
      rw [sub_add_cancel] at h1
      linarith
    · have h1 := (h (x + ε)).1
      rw [add_sub_cancel_right] at h1
      linarith
  exact congrArg sInf ((h F G).antisymm (h G F))

theorem wconvLevyDist_triangle (hF : P1.RvCdfLike F) (hG : P1.RvCdfLike G)
    (hH : P1.RvCdfLike H) : wconvLevyDist F H ≤ wconvLevyDist F G + wconvLevyDist G H := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have ha := wconv_levy_of_lt hF hG (lt_add_of_pos_right (wconvLevyDist F G) (half_pos hδ))
  have hb := wconv_levy_of_lt hG hH (lt_add_of_pos_right (wconvLevyDist G H) (half_pos hδ))
  have h1 := wconvLevyDist_nonneg F G
  have h2 := wconvLevyDist_nonneg G H
  set a := wconvLevyDist F G + δ / 2
  set b := wconvLevyDist G H + δ / 2
  have h3 : a + b ∈ {ε : ℝ | 0 < ε ∧ ∀ x, F (x - ε) - ε ≤ H x ∧ H x ≤ F (x + ε) + ε} := by
    refine ⟨by simp only [a, b]; linarith, fun x => ⟨?_, ?_⟩⟩
    · have h4 := (ha (x - b)).1
      have h5 := (hb x).1
      rw [sub_sub, add_comm b a] at h4
      linarith
    · have h4 := (ha (x + b)).2
      have h5 := (hb x).2
      rw [add_assoc, add_comm b a] at h4
      linarith
  refine (csInf_le (wconv_levy_bddBelow F H) h3).trans_eq ?_
  simp only [a, b]
  ring

theorem wconv_levy_le_of_zero (hF : P1.RvCdfLike F) (hG : P1.RvCdfLike G)
    (h : wconvLevyDist F G = 0) (x : ℝ) : G x ≤ F x := by
  have h1 : Tendsto (fun y => F y + (y - x)) (𝓝[>] x) (𝓝 (F x + (x - x))) :=
    (hF.2.1 x).add ((continuous_id.sub continuous_const).tendsto x |>.mono_left
      nhdsWithin_le_nhds)
  rw [sub_self, add_zero] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h2 := (wconv_levy_of_lt hF hG (h.trans_lt (sub_pos.2 hy)) x).2
  rwa [add_sub_cancel] at h2

theorem wconvLevyDist_eq_zero (hF : P1.RvCdfLike F) (hG : P1.RvCdfLike G) :
    wconvLevyDist F G = 0 ↔ F = G := by
  constructor
  · intro h
    funext x
    exact le_antisymm (wconv_levy_le_of_zero hG hF ((wconvLevyDist_comm G F).trans h) x)
      (wconv_levy_le_of_zero hF hG h x)
  · rintro rfl
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) (wconvLevyDist_nonneg F F)
    rw [zero_add]
    refine csInf_le (wconv_levy_bddBelow F F) ⟨hδ, fun x => ⟨?_, ?_⟩⟩
    · linarith [hF.1 (show x - δ ≤ x by linarith)]
    · linarith [hF.1 (show x ≤ x + δ by linarith)]

end Levy

section LevyProkhorov

variable {S : Type*} [MetricSpace S] [MeasurableSpace S]

/-- **Definition (Lévy-Prokhorov distance).** Let `(S, d)` be a metric space. For a set `A ⊆ S`
and `ε > 0`, let `A^ε = {x : d(x, A) < ε}`. The Lévy-Prokhorov distance of two laws `μ` and `ν` on
`S` is `π(μ, ν) = inf {ε > 0 : μ(A) ≤ ν(A^ε) + ε and ν(A) ≤ μ(A^ε) + ε for all Borel A}`.

In Lean: `A^ε` is `Metric.thickening ε A`. -/
@[book "def:wconv-levy-prokhorov"]
noncomputable def wconvLevyProkhorov (μ ν : Measure S) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ ∀ A, MeasurableSet A →
    μ.real A ≤ ν.real (Metric.thickening ε A) + ε ∧ ν.real A ≤ μ.real (Metric.thickening ε A) + ε}

omit [MetricSpace S] in
theorem wconv_real_le_iff (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 < ε) (A B : Set S) :
    μ.real A ≤ ν.real B + ε ↔ μ A ≤ ν B + ENNReal.ofReal ε := by
  rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν),
    ← ENNReal.ofReal_add measureReal_nonneg hε.le,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg measureReal_nonneg hε.le)]

/-- For laws, the distance of the chapter is Mathlib's `levyProkhorovDist`. -/
theorem wconvLevyProkhorov_eq (μ ν : Measure S) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : wconvLevyProkhorov μ ν = levyProkhorovDist μ ν := by
  have hbd : BddBelow {ε : ℝ | 0 < ε ∧ ∀ A, MeasurableSet A →
      μ.real A ≤ ν.real (Metric.thickening ε A) + ε ∧
      ν.real A ≤ μ.real (Metric.thickening ε A) + ε} := ⟨0, fun _ h => h.1.le⟩
  have hd0 : 0 ≤ levyProkhorovDist μ ν := ENNReal.toReal_nonneg
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) (le_csInf ⟨1, one_pos, ?_⟩ ?_)
  · have h0 : 0 < levyProkhorovDist μ ν + δ := by linarith
    have h1 : levyProkhorovEDist μ ν < ENNReal.ofReal (levyProkhorovDist μ ν + δ) :=
      (ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top μ ν)).2
        (lt_add_of_pos_right _ hδ)
    refine csInf_le hbd ⟨h0, fun A hA => ⟨?_, ?_⟩⟩
    · have h2 := left_measure_le_of_levyProkhorovEDist_lt h1 hA
      rw [ENNReal.toReal_ofReal h0.le] at h2
      exact (wconv_real_le_iff μ ν h0 _ _).2 h2
    · have h2 := right_measure_le_of_levyProkhorovEDist_lt h1 hA
      rw [ENNReal.toReal_ofReal h0.le] at h2
      exact (wconv_real_le_iff ν μ h0 _ _).2 h2
  · intro A _
    exact ⟨(measureReal_le_one).trans (le_add_of_nonneg_left measureReal_nonneg),
      (measureReal_le_one).trans (le_add_of_nonneg_left measureReal_nonneg)⟩
  · rintro ε ⟨hε, h⟩
    refine ENNReal.toReal_le_of_le_ofReal hε.le (sInf_le fun B hB => ?_)
    rw [ENNReal.toReal_ofReal hε.le]
    exact ⟨(wconv_real_le_iff μ ν hε _ _).1 (h B hB).1,
      (wconv_real_le_iff ν μ hε _ _).1 (h B hB).2⟩

/-- On a separable space, weak convergence is convergence in the Lévy-Prokhorov distance. -/
theorem wconvWeak_iff_levyProkhorov [BorelSpace S] [SeparableSpace S] (μs : ℕ → Measure S)
    [∀ n, IsProbabilityMeasure (μs n)] (μ : Measure S) [IsProbabilityMeasure μ] :
    wconvWeak μs μ ↔ Tendsto (fun n => wconvLevyProkhorov (μs n) μ) atTop (𝓝 0) := by
  rw [wconvWeak_iff_tendsto,
    (LevyProkhorov.probabilityMeasureHomeomorph (Ω := S)).isInducing.tendsto_nhds_iff,
    tendsto_iff_dist_tendsto_zero]
  refine tendsto_congr fun n => ?_
  rw [wconvLevyProkhorov_eq]
  rfl

/-- The Lévy distance is at most the Lévy-Prokhorov distance. -/
theorem wconvLevyDist_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wconvLevyDist (ProbabilityTheory.cdf μ) (ProbabilityTheory.cdf ν) ≤
      wconvLevyProkhorov μ ν := by
  have hsub : ∀ x ε : ℝ, Metric.thickening ε (Iic x) ⊆ Iic (x + ε) := fun x ε y hy => by
    obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.1 hy
    rw [Real.dist_eq] at hyz
    have h1 := (abs_lt.1 hyz).2
    have h2 : z ≤ x := hz
    exact mem_Iic.2 (by linarith)
  have hle : ∀ (κ : Measure ℝ) [IsProbabilityMeasure κ] (x ε : ℝ),
      κ.real (Metric.thickening ε (Iic x)) ≤ ProbabilityTheory.cdf κ (x + ε) := fun κ _ x ε => by
    rw [ProbabilityTheory.cdf_eq_real]
    exact measureReal_mono (hsub x ε)
  refine csInf_le_csInf (wconv_levy_bddBelow _ _) ⟨1, one_pos, fun A _ =>
    ⟨(measureReal_le_one).trans (le_add_of_nonneg_left measureReal_nonneg),
      (measureReal_le_one).trans (le_add_of_nonneg_left measureReal_nonneg)⟩⟩ ?_
  rintro ε ⟨hε, h⟩
  refine ⟨hε, fun x => ⟨?_, ?_⟩⟩
  · have h1 := (h (Iic (x - ε)) measurableSet_Iic).1
    have h2 := hle ν (x - ε) ε
    rw [sub_add_cancel] at h2
    rw [ProbabilityTheory.cdf_eq_real]
    linarith
  · have h1 := (h (Iic x) measurableSet_Iic).2
    have h2 := hle μ x ε
    rw [ProbabilityTheory.cdf_eq_real ν]
    linarith

/-- Weak convergence on the line is convergence in the Lévy distance. -/
theorem wconvWeak_iff_levyDist (μs : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μs n)]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    wconvWeak μs μ ↔ Tendsto (fun n => wconvLevyDist (ProbabilityTheory.cdf (μs n))
      (ProbabilityTheory.cdf μ)) atTop (𝓝 0) := by
  constructor
  · intro h
    exact squeeze_zero (fun n => wconvLevyDist_nonneg _ _) (fun n => wconvLevyDist_le (μs n) μ)
      ((wconvWeak_iff_levyProkhorov μs μ).1 h)
  · intro h
    refine (wconv_cdf μs μ).2 fun x hx => ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hF⟩ := Metric.continuousAt_iff.1 hx (ε / 2) (half_pos hε)
    have hm : 0 < min (δ / 2) (ε / 2) := lt_min (half_pos hδ) (half_pos hε)
    filter_upwards [h.eventually_lt_const hm] with n hn
    rw [wconvLevyDist_comm] at hn
    obtain ⟨h1, h2⟩ := wconv_levy_of_lt (pspace_cdfLike μ) (pspace_cdfLike (μs n)) hn x
    set η := min (δ / 2) (ε / 2)
    have hη1 : η ≤ δ / 2 := min_le_left _ _
    have hη2 : η ≤ ε / 2 := min_le_right _ _
    have h3 := hF (x := x - η) (by
      rw [Real.dist_eq, show x - η - x = -η by ring, abs_neg, abs_of_pos hm]
      linarith)
    have h4 := hF (x := x + η) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hm]
      linarith)
    rw [Real.dist_eq, abs_lt] at h3 h4 ⊢
    constructor <;> linarith [h3.1, h4.2]

/-- The laws on a separable metric space, with weak convergence, have a countable base. The space
embeds in the Hilbert cube, and the laws on the cube form a compact metrizable space. -/
theorem wconv_secondCountable {T : Type*} [MetricSpace T] [SeparableSpace T] [MeasurableSpace T]
    [BorelSpace T] : SecondCountableTopology (ProbabilityMeasure T) := by
  obtain ⟨F, hF⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := T)
  have hFm : Measurable F := hF.continuous.measurable
  let Φ : ProbabilityMeasure T → ProbabilityMeasure (ℕ → unitInterval) := fun ν =>
    ν.map F
  have hcont : Continuous Φ := ProbabilityMeasure.continuous_map hF.continuous
  have hind : IsInducing Φ := by
    refine isInducing_iff_nhds.2 fun ν => le_antisymm hcont.continuousAt.le_comap ?_
    have h1 : Tendsto Φ (comap Φ (𝓝 (Φ ν))) (𝓝 (Φ ν)) := tendsto_comap
    refine tendsto_id'.1 (tendsto_of_forall_isClosed_limsup_le' fun A hA => ?_)
    obtain ⟨B, hB, rfl⟩ := hF.isInducing.isClosed_iff.1 hA
    have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h1 hB
    have e : ∀ κ : ProbabilityMeasure T, ((Φ κ : ProbabilityMeasure (ℕ → unitInterval)) :
        Measure (ℕ → unitInterval)) B = (κ : Measure T) (F ⁻¹' B) := fun κ =>
      ProbabilityMeasure.map_apply' κ hFm.aemeasurable hB.measurableSet
    simp only [e] at h2
    exact h2
  let := metrizableSpaceMetric (ProbabilityMeasure (ℕ → unitInterval))
  have : SecondCountableTopology (ProbabilityMeasure (ℕ → unitInterval)) := inferInstance
  exact hind.secondCountableTopology

/-- A Cauchy sequence for the Lévy-Prokhorov distance has, for each `η > 0` and `r > 0`, a compact
set whose `r`-neighbourhood has a mass of at least `1 - η` under each term. -/
theorem wconv_cauchy_thickening {T : Type*} [MetricSpace T] [CompleteSpace T] [SeparableSpace T]
    [MeasurableSpace T] [BorelSpace T] {x : ℕ → LevyProkhorov (ProbabilityMeasure T)}
    (hx : CauchySeq x) {η : ℝ≥0} (hη : 0 < η) {r : ℝ} (hr : 0 < r) :
    ∃ C : Set T, IsCompact C ∧
      ∀ n, ((x n).toMeasure : Measure T) (Metric.cthickening r C)ᶜ ≤ η := by
  have hsc : SecondCountableTopology T := UniformSpace.secondCountable_of_separable T
  have hη' : (0 : ℝ≥0∞) < (η : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_ne_zero.2 hη.ne') ENNReal.ofNat_ne_top
  set δ : ℝ≥0∞ := min ((η : ℝ≥0∞) / 2) (ENNReal.ofReal r)
  have hδ : 0 < δ := lt_min hη' (ENNReal.ofReal_pos.2 hr)
  have hδr : δ.toReal ≤ r := ENNReal.toReal_le_of_le_ofReal hr.le (min_le_right _ _)
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff'.1 hx δ hδ
  let A : Set (ProbabilityMeasure T) := (fun i => (x i).toMeasure) '' Iic N
  have hA : IsCompact (closure A) := by
    have h1 : A.Finite := (finite_Iic N).image _
    rw [h1.isClosed.closure_eq]
    exact h1.isCompact
  obtain ⟨C, hC, hCA⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_of_isCompact_closure hA) _ hη'
  have hCi : ∀ i ≤ N, ((x i).toMeasure : Measure T) Cᶜ ≤ (η : ℝ≥0∞) / 2 := fun i hi =>
    hCA _ ⟨(x i).toMeasure, ⟨i, hi, rfl⟩, rfl⟩
  refine ⟨C, hC, fun n => ?_⟩
  rcases le_total n N with hn | hn
  · exact (measure_mono (compl_subset_compl.2 (Metric.self_subset_cthickening C))).trans
      ((hCi n hn).trans ENNReal.half_le_self)
  · have h1 : levyProkhorovEDist ((x n).toMeasure : Measure T) (x N).toMeasure < δ := hN n hn
    have h2 := right_measure_le_of_levyProkhorovEDist_lt h1 hC.isClosed.measurableSet
    set μ : Measure T := (x n).toMeasure.toMeasure
    set ν : Measure T := (x N).toMeasure.toMeasure
    set V := Metric.thickening δ.toReal C
    have hVm : MeasurableSet V := Metric.isOpen_thickening.measurableSet
    have h3 : μ V + μ Vᶜ ≤ μ V + (δ + (η : ℝ≥0∞) / 2) := by
      rw [prob_add_prob_compl hVm, ← prob_add_prob_compl (μ := ν) hC.isClosed.measurableSet,
        ← add_assoc]
      exact add_le_add h2 (hCi N le_rfl)
    have h4 := (ENNReal.add_le_add_iff_left (measure_ne_top μ V)).1 h3
    calc μ (Metric.cthickening r C)ᶜ ≤ μ Vᶜ := measure_mono (compl_subset_compl.2
          ((Metric.thickening_mono hδr C).trans (Metric.thickening_subset_cthickening r C)))
      _ ≤ δ + (η : ℝ≥0∞) / 2 := h4
      _ ≤ (η : ℝ≥0∞) / 2 + (η : ℝ≥0∞) / 2 := add_le_add_left (min_le_left _ _) _
      _ = η := ENNReal.add_halves _

/-- If the metric of a separable space is complete, then so is the Lévy-Prokhorov distance. -/
theorem wconv_levyProkhorov_complete {T : Type*} [MetricSpace T] [CompleteSpace T]
    [SeparableSpace T] [MeasurableSpace T] [BorelSpace T] :
    CompleteSpace (LevyProkhorov (ProbabilityMeasure T)) := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx => ?_
  have hsc : SecondCountableTopology T := UniformSpace.secondCountable_of_separable T
  let A : Set (ProbabilityMeasure T) := range fun n => (x n).toMeasure
  have ht : IsTightMeasureSet {((μ : ProbabilityMeasure T) : Measure T) | μ ∈ A} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨η, hη, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
    choose C hC hCx using fun m : ℕ =>
      wconv_cauchy_thickening hx (hη m) (r := 1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
    let K : Set T := ⋂ m : ℕ, Metric.cthickening (1 / ((m : ℝ) + 1)) (C m)
    have hKc : IsClosed K := isClosed_iInter fun m => Metric.isClosed_cthickening
    have hKt : TotallyBounded K := by
      rw [Metric.totallyBounded_iff]
      intro ρ hρ
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hρ)
      obtain ⟨t, ht, htC⟩ := Metric.totallyBounded_iff.1 (hC m).totallyBounded (ρ / 2)
        (half_pos hρ)
      refine ⟨t, ht, fun y hy => ?_⟩
      have h1 : y ∈ Metric.thickening (ρ / 2) (C m) :=
        Metric.cthickening_subset_thickening' (half_pos hρ) hm _ (mem_iInter.1 hy m)
      obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.1 h1
      obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (htC hz)
      refine mem_iUnion₂.2 ⟨w, hw, ?_⟩
      rw [Metric.mem_ball] at hzw ⊢
      linarith [dist_triangle y z w]
    refine ⟨K, hKt.isCompact_of_isClosed hKc, ?_⟩
    rintro - ⟨-, ⟨n, rfl⟩, rfl⟩
    calc ((x n).toMeasure : Measure T) Kᶜ
        = ((x n).toMeasure : Measure T) (⋃ m : ℕ, (Metric.cthickening (1 / ((m : ℝ) + 1))
          (C m))ᶜ) := by rw [compl_iInter]
      _ ≤ ∑' m : ℕ, ((x n).toMeasure : Measure T) (Metric.cthickening (1 / ((m : ℝ) + 1)) (C m))ᶜ :=
          measure_iUnion_le _
      _ ≤ ∑' m, (η m : ℝ≥0∞) := tsum_le_tsum fun m => hCx m n
      _ ≤ ε := hsum.le
  obtain ⟨ν, -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq
    fun n => subset_closure (mem_range_self n)
  have h1 := ((LevyProkhorov.probabilityMeasureHomeomorph (Ω := T)).continuous.tendsto ν).comp hlim
  exact ⟨_, tendsto_nhds_of_cauchySeq_of_subseq hx hφ.tendsto_atTop h1⟩

/-- The laws on a Polish space, with weak convergence, form a Polish space. -/
theorem wconv_polishSpace_laws {T : Type*} [TopologicalSpace T] [PolishSpace T]
    [MeasurableSpace T] [BorelSpace T] : PolishSpace (ProbabilityMeasure T) := by
  let := upgradeIsCompletelyMetrizable T
  have h1 : CompleteSpace (LevyProkhorov (ProbabilityMeasure T)) := wconv_levyProkhorov_complete
  have h2 : SecondCountableTopology (ProbabilityMeasure T) := wconv_secondCountable
  have h3 : SecondCountableTopology (LevyProkhorov (ProbabilityMeasure T)) :=
    (LevyProkhorov.probabilityMeasureHomeomorph (Ω := T)).symm.isInducing.secondCountableTopology
  have h4 : PolishSpace (LevyProkhorov (ProbabilityMeasure T)) := {}
  exact (LevyProkhorov.probabilityMeasureHomeomorph (Ω := T)).isClosedEmbedding.polishSpace

/-- **Proposition (metrics for weak convergence).** 1. The Lévy distance is a metric on the
distribution functions on `ℝ`, and `μ_n ⇒ μ` if and only if `L(F_n, F) → 0`. 2. On a separable
metric space `S`, the Lévy-Prokhorov distance is a metric on the laws, and `μ_n ⇒ μ` if and only
if `π(μ_n, μ) → 0`. 3. If `S` is Polish, then so is the space of laws on `S` with the metric `π`.

In Lean: the axioms of a metric are written out. The space of laws with the metric `π` is
`LevyProkhorov (ProbabilityMeasure S)`, whose distance is `π` by the first statement of part 3.
The last statement of part 3 adds that `π` is complete if the metric of `S` is complete. -/
@[book "prop:wconv-metric"]
theorem wconv_metric :
    ((∀ F G H : ℝ → ℝ, P1.RvCdfLike F → P1.RvCdfLike G → P1.RvCdfLike H →
        0 ≤ wconvLevyDist F G ∧ (wconvLevyDist F G = 0 ↔ F = G) ∧
        wconvLevyDist F G = wconvLevyDist G F ∧
        wconvLevyDist F H ≤ wconvLevyDist F G + wconvLevyDist G H) ∧
      ∀ (μs : ℕ → Measure ℝ) (μ : Measure ℝ), (∀ n, IsProbabilityMeasure (μs n)) →
        IsProbabilityMeasure μ → (wconvWeak μs μ ↔
          Tendsto (fun n => wconvLevyDist (ProbabilityTheory.cdf (μs n))
            (ProbabilityTheory.cdf μ)) atTop (𝓝 0))) ∧
    ∀ (S : Type*) [MetricSpace S] [MeasurableSpace S] [BorelSpace S],
      (SeparableSpace S →
        (∀ μ ν κ : Measure S, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
          IsProbabilityMeasure κ →
          0 ≤ wconvLevyProkhorov μ ν ∧ (wconvLevyProkhorov μ ν = 0 ↔ μ = ν) ∧
          wconvLevyProkhorov μ ν = wconvLevyProkhorov ν μ ∧
          wconvLevyProkhorov μ κ ≤ wconvLevyProkhorov μ ν + wconvLevyProkhorov ν κ) ∧
        ∀ (μs : ℕ → Measure S) (μ : Measure S), (∀ n, IsProbabilityMeasure (μs n)) →
          IsProbabilityMeasure μ →
          (wconvWeak μs μ ↔ Tendsto (fun n => wconvLevyProkhorov (μs n) μ) atTop (𝓝 0))) ∧
      (PolishSpace S →
        (∀ μ ν : LevyProkhorov (ProbabilityMeasure S),
          dist μ ν = wconvLevyProkhorov (μ.toMeasure : Measure S) ν.toMeasure) ∧
        PolishSpace (LevyProkhorov (ProbabilityMeasure S)) ∧
        (CompleteSpace S → CompleteSpace (LevyProkhorov (ProbabilityMeasure S)))) := by
  refine ⟨⟨fun F G H hF hG hH => ⟨wconvLevyDist_nonneg F G, wconvLevyDist_eq_zero hF hG,
    wconvLevyDist_comm F G, wconvLevyDist_triangle hF hG hH⟩, fun μs μ _ _ =>
    wconvWeak_iff_levyDist μs μ⟩, fun S _ _ _ => ⟨fun _ => ⟨?_, fun μs μ _ _ =>
    wconvWeak_iff_levyProkhorov μs μ⟩, fun _ => ⟨?_, ?_, ?_⟩⟩⟩
  · intro μ ν κ hμ hν hκ
    simp only [wconvLevyProkhorov_eq]
    refine ⟨ENNReal.toReal_nonneg, ⟨fun h => ?_, ?_⟩, levyProkhorovDist_comm μ ν,
      levyProkhorovDist_triangle μ ν κ⟩
    · have h1 : LevyProkhorov.ofMeasure (α := ProbabilityMeasure S) ⟨μ, hμ⟩ =
          LevyProkhorov.ofMeasure (α := ProbabilityMeasure S) ⟨ν, hν⟩ := eq_of_dist_eq_zero h
      exact congrArg (fun κ : LevyProkhorov (ProbabilityMeasure S) =>
        (κ.toMeasure : Measure S)) h1
    · rintro rfl
      exact levyProkhorovDist_self μ
  · intro μ ν
    rw [wconvLevyProkhorov_eq]
    rfl
  · have h1 : PolishSpace (ProbabilityMeasure S) := wconv_polishSpace_laws
    exact (LevyProkhorov.probabilityMeasureHomeomorph
      (Ω := S)).symm.isClosedEmbedding.polishSpace
  · intro _
    exact wconv_levyProkhorov_complete

end LevyProkhorov

end Math3.P3
