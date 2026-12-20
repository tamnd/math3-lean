/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.T5
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sequences
import Math3.Core

/-!
# G1 Chapter 6: Countability and Separation Axioms

The statements of Chapter 6 of G1 Topology. The countability axioms of the book are
`FirstCountableTopology`, `SecondCountableTopology`, `SeparableSpace` and `LindelofSpace` of
Mathlib. The book asks a regular space and a normal space to be `T₁`; `RegularSpace` and
`NormalSpace` of Mathlib do not, so a regular space of the book is `T1Space X ∧ RegularSpace X`,
and a normal space of the book is `T1Space X ∧ NormalSpace X`.

These statements are not stated here: the Sorgenfrey line `prop:sax-sorgenfrey`, the lemma of
Jones `thm:sax-jones`, the Sorgenfrey plane `prop:sax-sorgenfrey-plane`, and the Moore plane
`def:sax-moore-plane` and `prop:sax-moore-plane`.
-/

universe u

namespace Math3.G1

open Set Filter Topology TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Countability axioms -/

/-- A family `B` of neighbourhoods of `x` is a neighbourhood basis at `x` when each neighbourhood
of `x` contains a set of `B`. A space `X` is first countable when each point of `X` has a
countable neighbourhood basis. -/
@[book "def:sax-first-countable"]
def IsFirstCountableBook (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ B : Set (Set X), B.Countable ∧ (∀ b ∈ B, b ∈ 𝓝 x) ∧ ∀ U ∈ 𝓝 x, ∃ b ∈ B, b ⊆ U

/-- The first countable spaces of the book are the spaces with `FirstCountableTopology X` in
Mathlib. -/
@[book "def:sax-first-countable"]
theorem isFirstCountableBook_iff : IsFirstCountableBook X ↔ FirstCountableTopology X := by
  constructor
  · intro h
    refine ⟨fun x => ?_⟩
    obtain ⟨B, hBc, hBn, hBU⟩ := h x
    refine ⟨B, hBc, le_antisymm (le_generate_iff.mpr hBn) (Filter.le_def.mpr fun U hU => ?_)⟩
    obtain ⟨b, hb, hbU⟩ := hBU U hU
    exact mem_of_superset (mem_generate_of_mem hb) hbU
  · intro _ x
    obtain ⟨u, hu⟩ := (𝓝 x).exists_antitone_basis
    refine ⟨range u, countable_range u, forall_mem_range.mpr hu.mem, fun U hU => ?_⟩
    obtain ⟨n, hn⟩ := hu.mem_iff.mp hU
    exact ⟨u n, mem_range_self n, hn⟩

/-- A space is second countable when its topology has a countable basis. -/
@[book "def:sax-second-countable"]
def IsSecondCountableBook (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ B : Set (Set X), B.Countable ∧ IsTopologicalBasis B

/-- The second countable spaces of the book are the spaces with `SecondCountableTopology X` in
Mathlib. -/
@[book "def:sax-second-countable"]
theorem isSecondCountableBook_iff : IsSecondCountableBook X ↔ SecondCountableTopology X := by
  constructor
  · rintro ⟨B, hBc, hB⟩
    exact hB.secondCountableTopology hBc
  · intro _
    obtain ⟨B, hBc, -, hB⟩ := exists_countable_basis X
    exact ⟨B, hBc, hB⟩

/-- A space `X` is a Lindelöf space when each open cover of `X` has a countable subcover. -/
@[book "def:sax-lindelof"]
def IsLindelofBook (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) → ⋃ i, U i = univ →
    ∃ t : Set ι, t.Countable ∧ ⋃ i ∈ t, U i = univ

/-- The Lindelöf spaces of the book are the spaces with `LindelofSpace X` in Mathlib. -/
@[book "def:sax-lindelof"]
theorem isLindelofBook_iff (X : Type u) [TopologicalSpace X] :
    IsLindelofBook X ↔ LindelofSpace X := by
  rw [← isLindelof_univ_iff, isLindelof_iff_countable_subcover]
  simp only [univ_subset_iff]
  exact ⟨fun h _ U hU hc => h _ U hU hc, fun h _ U hU hc => h U hU hc⟩

/-- The sequence lemma. Let `X` be a first countable space.
1. A point `x` lies in the closure of `A` exactly when some sequence of points of `A` converges
   to `x`.
2. A map `f : X → Y` is continuous exactly when `xₙ → x` gives `f(xₙ) → f(x)` for each convergent
   sequence of `X`. -/
@[book "thm:sax-sequence-lemma"]
theorem sequence_lemma [FirstCountableTopology X] :
    (∀ (A : Set X) (x : X),
      x ∈ closure A ↔ ∃ s : ℕ → X, (∀ n, s n ∈ A) ∧ Tendsto s atTop (𝓝 x)) ∧
      ∀ f : X → Y, Continuous f ↔
        ∀ (s : ℕ → X) (x : X), Tendsto s atTop (𝓝 x) → Tendsto (f ∘ s) atTop (𝓝 (f x)) :=
  ⟨fun _ _ => mem_closure_iff_seq_limit, fun _ => continuous_iff_seqContinuous.trans
    ⟨fun h _ _ hs => h hs, fun h _ _ hs => h _ _ hs⟩⟩

/-- 1. A second countable space is first countable, separable and Lindelöf.
2. For a metric space `M` these three properties are equivalent: `M` is second countable, `M` is
   separable, `M` is a Lindelöf space. -/
@[book "thm:sax-second-countable"]
theorem second_countable_facts (M : Type*) [PseudoMetricSpace M] :
    (SecondCountableTopology X →
      FirstCountableTopology X ∧ SeparableSpace X ∧ LindelofSpace X) ∧
      (SecondCountableTopology M ↔ SeparableSpace M) ∧ (SeparableSpace M ↔ LindelofSpace M) := by
  refine ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨fun _ => inferInstance, fun _ => UniformSpace.secondCountable_of_separable M⟩,
    fun _ => ?_, fun _ => inferInstance⟩
  have := UniformSpace.secondCountable_of_separable M
  infer_instance

/-! ### Separation axioms -/

/-- A space `X` is a `T₀` space when for any two different points of `X` some open set holds one
of them and not the other. -/
@[book "def:sax-t0"]
def IsT0Book (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x y : X, x ≠ y → ∃ U : Set X, IsOpen U ∧ ((x ∈ U ∧ y ∉ U) ∨ (y ∈ U ∧ x ∉ U))

/-- The `T₀` spaces of the book are the spaces with `T0Space X` in Mathlib. -/
@[book "def:sax-t0"]
theorem isT0Book_iff : IsT0Book X ↔ T0Space X := by
  rw [t0Space_iff_exists_isOpen_xor_mem]
  rfl

/-- A space `X` is a `T₁` space when for any two different points `x` and `y` of `X` some open set
holds `x` and not `y`. -/
@[book "def:sax-t1"]
def IsT1Book (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x y : X, x ≠ y → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ y ∉ U

/-- The `T₁` spaces of the book are the spaces with `T1Space X` in Mathlib. -/
@[book "def:sax-t1"]
theorem isT1Book_iff : IsT1Book X ↔ T1Space X := by
  rw [t1Space_iff_exists_open]
  rfl

/-- For a space `X` these statements are equivalent.
1. The space `X` is a `T₁` space.
2. Each set `{x}` is closed.
3. Each finite subset of `X` is closed. -/
@[book "prop:sax-t1-closed"]
theorem t1_closed_iff :
    (T1Space X ↔ ∀ x : X, IsClosed ({x} : Set X)) ∧
      (T1Space X ↔ ∀ s : Set X, s.Finite → IsClosed s) :=
  ⟨⟨fun h => h.t1, fun h => ⟨h⟩⟩,
    ⟨fun _ _ hs => hs.isClosed, fun h => ⟨fun x => h _ (finite_singleton x)⟩⟩⟩

/-- A `T₁` space `X` is a regular space when for each closed set `F` and each point `x ∉ F` there
are disjoint open sets `U ⊇ F` and `V ∋ x`. -/
@[book "def:sax-regular"]
def IsRegularBook (X : Type*) [TopologicalSpace X] : Prop :=
  T1Space X ∧ ∀ (F : Set X) (x : X), IsClosed F → x ∉ F →
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ F ⊆ U ∧ x ∈ V ∧ Disjoint U V

/-- The regular spaces of the book are the spaces with `T1Space X` and `RegularSpace X` in
Mathlib. -/
@[book "def:sax-regular"]
theorem isRegularBook_iff : IsRegularBook X ↔ T1Space X ∧ RegularSpace X := by
  refine and_congr_right fun _ => ⟨fun h => ⟨fun {s a} hs ha => ?_⟩, fun h F x hF hx => ?_⟩
  · obtain ⟨U, V, hU, hV, hsU, haV, hUV⟩ := h s a hs ha
    rw [← nhdsSet_singleton]
    exact separatedNhds_iff_disjoint.mp ⟨U, V, hU, hV, hsU, singleton_subset_iff.mpr haV, hUV⟩
  · have hd := h.regular hF hx
    rw [← nhdsSet_singleton, ← separatedNhds_iff_disjoint] at hd
    obtain ⟨U, V, hU, hV, hFU, hxV, hUV⟩ := hd
    exact ⟨U, V, hU, hV, hFU, hxV rfl, hUV⟩

/-- A `T₁` space `X` is a normal space when for any two disjoint closed sets `F` and `G` there are
disjoint open sets `U ⊇ F` and `V ⊇ G`. -/
@[book "def:sax-normal"]
def IsNormalBook (X : Type*) [TopologicalSpace X] : Prop :=
  T1Space X ∧ ∀ F G : Set X, IsClosed F → IsClosed G → Disjoint F G →
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ F ⊆ U ∧ G ⊆ V ∧ Disjoint U V

/-- The normal spaces of the book are the spaces with `T1Space X` and `NormalSpace X` in
Mathlib. -/
@[book "def:sax-normal"]
theorem isNormalBook_iff : IsNormalBook X ↔ T1Space X ∧ NormalSpace X :=
  and_congr_right fun _ => ⟨fun h => ⟨h⟩, fun h => h.normal⟩

/-- 1. A space `X` is regular exactly when for each point `x` and each open `U ∋ x` there is an
   open `V` with `x ∈ V ⊆ cl V ⊆ U`.
2. A space `X` is normal exactly when for each closed `F` and each open `U ⊇ F` there is an open
   `V` with `F ⊆ V ⊆ cl V ⊆ U`.

The book asks `X` to be `T₁`; these forms hold without it. -/
@[book "prop:sax-regular-nbhd"]
theorem regular_normal_nbhd :
    (RegularSpace X ↔ ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ V, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U) ∧
      (NormalSpace X ↔ ∀ F U : Set X, IsClosed F → IsOpen U → F ⊆ U →
        ∃ V, IsOpen V ∧ F ⊆ V ∧ closure V ⊆ U) := by
  refine ⟨⟨fun _ x U hU hx => ?_, fun h => ?_⟩, ⟨fun _ F U hF hU hFU => ?_, fun h => ?_⟩⟩
  · obtain ⟨t, ht, htc, htU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hx)
    exact ⟨interior t, isOpen_interior, mem_interior_iff_mem_nhds.mpr ht,
      (closure_minimal interior_subset htc).trans htU⟩
  · refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs => ?_
    obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.mp hs
    obtain ⟨V, hV, hxV, hVU⟩ := h x U hU hxU
    exact ⟨closure V, mem_of_superset (hV.mem_nhds hxV) subset_closure, isClosed_closure,
      hVU.trans hUs⟩
  · exact normal_exists_closure_subset hF hU hFU
  · refine ⟨fun F G hF hG hFG => ?_⟩
    obtain ⟨V, hV, hFV, hVG⟩ := h F Gᶜ hF hG.isOpen_compl hFG.subset_compl_right
    exact ⟨V, (closure V)ᶜ, hV, isClosed_closure.isOpen_compl, hFV,
      fun x hx hxc => hVG hxc hx, (disjoint_compl_right (a := closure V)).mono_left subset_closure⟩

/-- A compact Hausdorff space is normal. -/
@[book "thm:sax-compact-normal"]
theorem compact_normal [CompactSpace X] [T2Space X] : IsNormalBook X :=
  isNormalBook_iff.mpr ⟨inferInstance, inferInstance⟩

/-- A regular Lindelöf space is normal. -/
@[book "thm:sax-lindelof-normal"]
theorem lindelof_normal [T1Space X] [RegularSpace X] [LindelofSpace X] : IsNormalBook X :=
  isNormalBook_iff.mpr ⟨inferInstance, inferInstance⟩

/-- A metric space is normal. -/
@[book "thm:sax-metric-normal"]
theorem metric_normal (M : Type*) [MetricSpace M] : IsNormalBook M :=
  isNormalBook_iff.mpr ⟨inferInstance, inferInstance⟩

/-- A well-ordered set with its order topology is normal. Mathlib proves this for each linear
order with its order topology. -/
@[book "prop:sax-well-ordered-normal"]
theorem well_ordered_normal (W : Type*) [TopologicalSpace W] [LinearOrder W] [OrderTopology W] :
    IsNormalBook W :=
  isNormalBook_iff.mpr ⟨inferInstance, inferInstance⟩

/-- 1. The properties `T₀`, `T₁`, Hausdorff, regular, first countable and second countable pass to
   each subspace. Normality and the Lindelöf property pass to each closed subspace.
2. The properties `T₀`, `T₁`, Hausdorff and regular pass to each product. First countable, second
   countable and separable pass to each countable product. -/
@[book "prop:sax-products"]
theorem subspaces_products {ι : Type*} (Z : ι → Type*) [∀ i, TopologicalSpace (Z i)] :
    (∀ s : Set X, (T0Space X → T0Space s) ∧ (T1Space X → T1Space s) ∧ (T2Space X → T2Space s) ∧
      (RegularSpace X → RegularSpace s) ∧ (FirstCountableTopology X → FirstCountableTopology s) ∧
        (SecondCountableTopology X → SecondCountableTopology s)) ∧
      (∀ F : Set X, IsClosed F → (NormalSpace X → NormalSpace F) ∧
        (LindelofSpace X → LindelofSpace F)) ∧
      ((∀ i, T0Space (Z i)) → T0Space (∀ i, Z i)) ∧ ((∀ i, T1Space (Z i)) → T1Space (∀ i, Z i)) ∧
      ((∀ i, T2Space (Z i)) → T2Space (∀ i, Z i)) ∧
      ((∀ i, RegularSpace (Z i)) → RegularSpace (∀ i, Z i)) ∧
      (Countable ι → ((∀ i, FirstCountableTopology (Z i)) → FirstCountableTopology (∀ i, Z i)) ∧
        ((∀ i, SecondCountableTopology (Z i)) → SecondCountableTopology (∀ i, Z i)) ∧
        ((∀ i, SeparableSpace (Z i)) → SeparableSpace (∀ i, Z i))) := by
  refine ⟨fun s => ⟨fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance⟩,
    fun F hF => ⟨fun _ => hF.isClosedEmbedding_subtypeVal.normalSpace,
      fun _ => isLindelof_iff_lindelofSpace.mp hF.isLindelof⟩,
    fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => ⟨fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance⟩⟩

end Math3.G1
