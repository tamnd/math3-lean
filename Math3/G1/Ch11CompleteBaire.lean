/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.MetricSpace.Polish
import Math3.G1.Ch10Metrization

/-!
# G1 Chapter 11: Complete metric spaces and Baire spaces

The statements of Chapter 11 of G1 Topology. A completely metrizable space of the book is a space
with `IsCompletelyMetrizableSpace X` in Mathlib, a Polish space is a space with `PolishSpace X`,
a Cauchy filter is a filter with `Cauchy`, and a complete uniform space is a space with
`CompleteSpace X`.

These statements are not stated here: the homeomorphism of `(0, 1)` and `ℝ`
`prop:cplt-not-topological`, the converse `thm:cplt-gdelta-converse` for subspaces of a metric
space, the space `ℚ` `prop:cplt-rationals`, the continued fractions `thm:cplt-nn-irrationals`, and
the uniform structure of a topological group `prop:cplt-group-uniform`.
-/

namespace Math3.G1

open Set Filter Topology TopologicalSpace
open scoped SetRel Uniformity

variable {X : Type*} [TopologicalSpace X]

/-! ### Completely metrizable spaces -/

/-- A space is completely metrizable when it has a compatible metric `m` that is complete. -/
@[book "def:cplt-completely-metrizable"]
def IsCompletelyMetrizableBook (X : Type*) [t : TopologicalSpace X] : Prop :=
  ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t ∧ @CompleteSpace X m.toUniformSpace

/-- The completely metrizable spaces of the book are the spaces with
`IsCompletelyMetrizableSpace X` in Mathlib. -/
theorem isCompletelyMetrizableBook_iff :
    IsCompletelyMetrizableBook X ↔ IsCompletelyMetrizableSpace X :=
  ⟨fun h => ⟨h⟩, fun h => h.complete⟩

/-- **The Baire category theorem.** In a completely metrizable space each countable intersection
of dense open sets is dense. -/
@[book "cor:cplt-baire"]
theorem baire [IsCompletelyMetrizableSpace X] {f : ℕ → Set X} (ho : ∀ n, IsOpen (f n))
    (hd : ∀ n, Dense (f n)) : Dense (⋂ n, f n) :=
  dense_iInter_of_isOpen ho hd

/-- An open set `U` of a complete metric space is completely metrizable.

Partial: The metric `ρ` is left out. -/
@[book "thm:cplt-open-subset"]
theorem open_subset {M : Type*} [MetricSpace M] [CompleteSpace M] {U : Set M} (hU : IsOpen U) :
    IsCompletelyMetrizableSpace U :=
  hU.isCompletelyMetrizableSpace

/-- **The theorem of Alexandrov.** A `G_δ` set of a completely metrizable space is completely
metrizable. -/
@[book "thm:cplt-alexandrov"]
theorem alexandrov [IsCompletelyMetrizableSpace X] {s : Set X} (hs : IsGδ s) :
    IsCompletelyMetrizableSpace s :=
  hs.isCompletelyMetrizableSpace

/-- The irrational numbers are completely metrizable. -/
@[book "thm:cplt-irrationals"]
theorem irrationals : IsCompletelyMetrizableSpace {x : ℝ | Irrational x} :=
  IsGδ.setOfPred_irrational.isCompletelyMetrizableSpace

/-! ### Polish spaces -/

/-- A Polish space is a separable completely metrizable space. -/
@[book "def:cplt-polish"]
def IsPolishBook (X : Type*) [TopologicalSpace X] : Prop :=
  SeparableSpace X ∧ IsCompletelyMetrizableBook X

/-- The Polish spaces of the book are the spaces with `PolishSpace X` in Mathlib. -/
theorem isPolishBook_iff : IsPolishBook X ↔ PolishSpace X := by
  rw [IsPolishBook, isCompletelyMetrizableBook_iff]
  constructor
  · rintro ⟨_, _⟩
    infer_instance
  · intro _
    exact ⟨inferInstance, inferInstance⟩

/-- The Baire space of sequences is the product `ℕ^ℕ` of countably many copies of the discrete
space `ℕ`. -/
@[book "def:cplt-baire-sequence-space"]
abbrev BaireSeqBook : Type := ℕ → ℕ

/-- Each nonempty Polish space is the image of a continuous map from the Baire space of
sequences. -/
@[book "thm:cplt-polish-image"]
theorem polish_image [PolishSpace X] [Nonempty X] :
    ∃ f : BaireSeqBook → X, Continuous f ∧ Function.Surjective f :=
  PolishSpace.exists_nat_nat_continuous_surjective X

/-! ### Locally compact Hausdorff spaces -/

/-- In a locally compact Hausdorff space, each point `x` of an open set `W` has an open
neighbourhood `V` with `closure V` compact and inside `W`. -/
@[book "lem:cplt-lch-closures"]
theorem lch_closures [LocallyCompactSpace X] [T2Space X] {W : Set X} (hW : IsOpen W) {x : X}
    (hx : x ∈ W) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ W := by
  obtain ⟨V, hV, hxV, hVW, hc⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hW (singleton_subset_iff.mpr hx)
  exact ⟨V, hV, singleton_subset_iff.mp hxV, hc, hVW⟩

/-- **The Baire category theorem** for locally compact Hausdorff spaces. In such a space each
countable intersection of dense open sets is dense. -/
@[book "thm:cplt-baire-lch"]
theorem baire_lch [LocallyCompactSpace X] [T2Space X] {f : ℕ → Set X} (ho : ∀ n, IsOpen (f n))
    (hd : ∀ n, Dense (f n)) : Dense (⋂ n, f n) :=
  dense_iInter_of_isOpen ho hd

/-- A nonempty countable locally compact Hausdorff space has an isolated point. -/
@[book "prop:cplt-countable-lch"]
theorem countable_lch [Countable X] [Nonempty X] [LocallyCompactSpace X] [T2Space X] :
    ∃ x : X, IsOpen ({x} : Set X) := by
  obtain ⟨x, y, hy⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun x : X => ({x} : Set X)) (fun _ => isClosed_singleton) (iUnion_of_singleton X)
  have hyx : y = x := interior_subset hy
  subst hyx
  exact ⟨y, interior_eq_iff_isOpen.mp
    (Subset.antisymm interior_subset (singleton_subset_iff.mpr hy))⟩

/-- A countable locally compact Hausdorff topological group is discrete. -/
@[book "prop:cplt-countable-lch"]
theorem countable_lch_group {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Countable G] [LocallyCompactSpace G] [T2Space G] : DiscreteTopology G := by
  obtain ⟨x, hx⟩ := countable_lch (X := G)
  apply discreteTopology_of_isOpen_singleton_one
  have h := (Homeomorph.mulLeft x⁻¹).isOpenMap _ hx
  rw [image_singleton, Homeomorph.coe_mulLeft] at h
  simpa using h

/-! ### Uniform spaces -/

section Uniform

variable {α : Type*}

/-- A uniform structure on `α` is a filter `𝓤` on `α × α` with these properties: each `U ∈ 𝓤`
contains the diagonal, the inverse of each `U ∈ 𝓤` is in `𝓤`, and for each `U ∈ 𝓤` there is a
`V ∈ 𝓤` with `V ∘ V ⊆ U`. -/
@[book "def:cplt-uniform-space"]
def IsUniformStructureBook (𝓤' : Filter (α × α)) : Prop :=
  (∀ U ∈ 𝓤', ∀ x, (x, x) ∈ U) ∧ (∀ U ∈ 𝓤', Prod.swap ⁻¹' U ∈ 𝓤') ∧
    ∀ U ∈ 𝓤', ∃ V ∈ 𝓤', ∀ x y z, (x, y) ∈ V → (y, z) ∈ V → (x, z) ∈ U

/-- The uniformity `𝓤 α` of a uniform space of Mathlib is a uniform structure of the book. -/
theorem isUniformStructureBook_uniformity [UniformSpace α] : IsUniformStructureBook (𝓤 α) := by
  refine ⟨fun U hU x => refl_mem_uniformity hU, fun U hU => symm_le_uniformity hU,
    fun U hU => ?_⟩
  obtain ⟨V, hV, hVU⟩ := comp_mem_uniformity_sets hU
  exact ⟨V, hV, fun x y z hxy hyz => hVU (SetRel.prodMk_mem_comp hxy hyz)⟩

/-- For an entourage `U` and a point `x`, `U[x]` is the set of the points `y` with
`(x, y) ∈ U`. -/
@[book "def:cplt-entourage"]
def entourageBallBook (U : Set (α × α)) (x : α) : Set α :=
  {y | (x, y) ∈ U}

/-- Let `(X, d)` be a metric space, and let `U_ε = {(x, y) : d(x, y) < ε}`. The sets that contain
some `U_ε` with `ε > 0` form a uniform structure. Its topology is the metric topology, and its
uniformly continuous maps between metric spaces are those of N3.

In Lean: the uniform structure is Mathlib's `𝓤 α` of the metric space. The first part says that
its sets are the sets that contain some `U_ε`, and that it satisfies the axioms of
`def:cplt-uniform-space`. A set `s` is open for the uniform structure when `U[x] ⊆ s` for
some entourage `U` at each `x ∈ s`, and this holds exactly when `s` is open for the metric. -/
@[book "prop:cplt-metric-uniform"]
theorem metric_uniform {Y : Type*} [PseudoMetricSpace α] [PseudoMetricSpace Y] :
    (∀ s : Set (α × α), s ∈ 𝓤 α ↔ ∃ ε > 0, ∀ {a b : α}, dist a b < ε → (a, b) ∈ s) ∧
      IsUniformStructureBook (𝓤 α) ∧
      (∀ s : Set α, (∀ x ∈ s, {p : α × α | p.1 = x → p.2 ∈ s} ∈ 𝓤 α) ↔
        ∀ x ∈ s, ∃ ε > 0, Metric.ball x ε ⊆ s) ∧
      ∀ f : α → Y, UniformContinuous f ↔
        ∀ ε > 0, ∃ δ > 0, ∀ {a b : α}, dist a b < δ → dist (f a) (f b) < ε :=
  ⟨fun _ => Metric.mem_uniformity_dist, isUniformStructureBook_uniformity,
    fun _ => isOpen_uniformity.symm.trans Metric.isOpen_iff, fun _ => Metric.uniformContinuous_iff⟩

/-- A filter `F` on a uniform space is a Cauchy filter when for each entourage `U` there is an
`A ∈ F` with `A × A ⊆ U`. A filter of the book does not contain the empty set, so here `F` is
`NeBot`. -/
@[book "def:cplt-cauchy-filter"]
def IsCauchyFilterBook [UniformSpace α] (F : Filter α) : Prop :=
  F.NeBot ∧ ∀ U ∈ 𝓤 α, ∃ A ∈ F, A ×ˢ A ⊆ U

/-- A uniform space is complete when each Cauchy filter converges. -/
@[book "def:cplt-cauchy-filter"]
def IsCompleteBook (α : Type*) [UniformSpace α] : Prop :=
  ∀ F : Filter α, IsCauchyFilterBook F → ∃ x, F ≤ 𝓝 x

/-- The Cauchy filters of the book are the filters with `Cauchy` in Mathlib. -/
theorem isCauchyFilterBook_iff [UniformSpace α] {F : Filter α} :
    IsCauchyFilterBook F ↔ Cauchy F :=
  cauchy_iff.symm

/-- The complete uniform spaces of the book are the spaces with `CompleteSpace α` in Mathlib. -/
theorem isCompleteBook_iff [UniformSpace α] : IsCompleteBook α ↔ CompleteSpace α :=
  ⟨fun h => ⟨fun hF => h _ (isCauchyFilterBook_iff.mpr hF)⟩,
    fun _ _ hF => CompleteSpace.complete (isCauchyFilterBook_iff.mp hF)⟩

/-- A metric space is complete as a uniform space exactly when each Cauchy sequence converges. -/
@[book "prop:cplt-metric-complete"]
theorem metric_complete [PseudoMetricSpace α] :
    IsCompleteBook α ↔ ∀ u : ℕ → α, (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < ε) →
      ∃ a, Tendsto u atTop (𝓝 a) := by
  rw [isCompleteBook_iff]
  constructor
  · intro _ u hu
    exact cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr hu)
  · intro h
    exact Metric.complete_of_cauchySeq_tendsto fun u hu => h u (Metric.cauchySeq_iff.mp hu)

end Uniform

end Math3.G1
