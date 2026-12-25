/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Math3.G1.Ch01SpacesBases

/-!
# G1 Chapter 5: Compact Spaces

The statements of Chapter 5 of G1 Topology. A compact space of the book is `CompactSpace X` of
Mathlib, and a compact set is a set with `IsCompact K`. A Hausdorff space is `T2Space X`. The
locally compact spaces of the book, with a compact neighbourhood at each point, are
`WeaklyLocallyCompactSpace X`; for a Hausdorff space this is the same as `LocallyCompactSpace X`.
The one-point compactification is `OnePoint X`.

These statements are not stated here: the fourth part of `thm:tcpt-variants` (the four forms agree
for a metric space), and `prop:tcpt-omega-one` (the space `[0, ω₁)`).
-/

universe u

namespace Math3.G1

open Set Filter Topology Function

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Compact spaces -/

/-- A topological space `X` is compact when each open cover of `X` has a finite subcover. Here an
open cover is a family `U : ι → Set X` of open sets with union `X`. -/
@[book "def:tcpt-compact"]
def IsCompactSpaceBook (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) → ⋃ i, U i = univ →
    ∃ t : Finset ι, ⋃ i ∈ t, U i = univ

/-- The compact spaces of the book are the spaces with `CompactSpace X` in Mathlib, and a subset
`K` is compact as a subspace exactly when `IsCompact K`. -/
theorem isCompactSpaceBook_iff (X : Type u) [TopologicalSpace X] :
    (IsCompactSpaceBook X ↔ CompactSpace X) ∧ ∀ K : Set X, IsCompactSpaceBook K ↔ IsCompact K := by
  have key : ∀ (Z : Type u) [TopologicalSpace Z], IsCompactSpaceBook Z ↔ CompactSpace Z := by
    intro Z _
    rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
    simp only [univ_subset_iff]
    exact ⟨fun h _ U hU hc => h _ U hU hc, fun h _ U hU hc => h U hU hc⟩
  exact ⟨key X, fun K => (key K).trans isCompact_iff_compactSpace.symm⟩

/-- A topological space `X` is compact exactly when each family of closed sets of `X` with the
finite intersection property has a nonempty intersection. -/
@[book "thm:tcpt-fip"]
theorem compact_iff_fip (X : Type u) [TopologicalSpace X] :
    CompactSpace X ↔ ∀ (ι : Type u) (C : ι → Set X), (∀ i, IsClosed (C i)) →
      (∀ t : Finset ι, (⋂ i ∈ t, C i).Nonempty) → (⋂ i, C i).Nonempty := by
  rw [← isCompact_univ_iff, isCompact_iff_finite_subfamily_closed]
  simp only [univ_disjoint, ← not_nonempty_iff_eq_empty]
  constructor
  · intro h ι C hC hfin
    by_contra hne
    obtain ⟨t, ht⟩ := h C hC hne
    exact ht (hfin t)
  · intro h ι C hC hne
    by_contra hall
    push Not at hall
    exact hne (h ι C hC hall)

/-! ### Hausdorff spaces -/

/-- A topological space `X` is a Hausdorff space when for any two different points `x` and `y` of
`X` there are disjoint open sets `U` and `V` with `x ∈ U` and `y ∈ V`. -/
@[book "def:tcpt-hausdorff"]
def IsHausdorffBook (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x y : X, x ≠ y → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V

/-- The Hausdorff spaces of the book are the spaces with `T2Space X` in Mathlib. -/
theorem isHausdorffBook_iff : IsHausdorffBook X ↔ T2Space X :=
  ⟨fun h => ⟨fun x y hxy => h x y hxy⟩, fun h _ _ hxy => h.t2 hxy⟩

/-- In a Hausdorff space a sequence has at most one limit. -/
@[book "prop:tcpt-unique-limits"]
theorem unique_limits [T2Space X] (s : ℕ → X) (a b : X) (ha : Tendsto s atTop (𝓝 a))
    (hb : Tendsto s atTop (𝓝 b)) : a = b :=
  tendsto_nhds_unique ha hb

/-- A closed subset `F` of a compact space `X` is compact. -/
@[book "thm:tcpt-closed-subset"]
theorem closed_subset_compact [CompactSpace X] {F : Set X} (hF : IsClosed F) : IsCompact F :=
  hF.isCompact

/-- Let `X` be a Hausdorff space, let `K ⊆ X` be compact, and let `x ∉ K`. Then there are disjoint
open sets `U ⊇ K` and `V ∋ x`. In particular, `K` is closed. -/
@[book "thm:tcpt-compact-closed"]
theorem compact_separation [T2Space X] {K : Set X} (hK : IsCompact K) :
    (∀ x ∉ K, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ x ∈ V ∧ Disjoint U V) ∧
      IsClosed K := by
  refine ⟨fun x hx => ?_, hK.isClosed⟩
  obtain ⟨U, V, hU, hV, hKU, hxV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact hK isCompact_singleton (disjoint_singleton_right.mpr hx)
  exact ⟨U, V, hU, hV, hKU, hxV rfl, hUV⟩

/-- Let `f : X → Y` be continuous and let `K ⊆ X` be compact. Then `f(K)` is compact. -/
@[book "thm:tcpt-image"]
theorem compact_image {f : X → Y} (hf : Continuous f) {K : Set X} (hK : IsCompact K) :
    IsCompact (f '' K) :=
  hK.image hf

/-- Let `X` be compact, let `Y` be a Hausdorff space, and let `f : X → Y` be continuous. Then `f`
is a closed map. If `f` is a bijection, then it is a homeomorphism. -/
@[book "thm:tcpt-homeomorphism"]
theorem compact_to_hausdorff [CompactSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f) :
    IsClosedMap f ∧ (Bijective f → IsHomeomorph f) :=
  ⟨hf.isClosedMap, fun hb =>
    isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨hf, hf.isClosedMap, hb⟩⟩

/-- The tube lemma. Let `Y` be compact and let `x ∈ X`. Then each open set `N` of `X × Y` that
contains the slice `{x} × Y` contains a tube `W × Y` about it, with `W` open and `x ∈ W`. -/
@[book "thm:tcpt-tube"]
theorem tube_lemma [CompactSpace Y] (x : X) {N : Set (X × Y)} (hN : IsOpen N)
    (hx : ({x} : Set X) ×ˢ (univ : Set Y) ⊆ N) : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ×ˢ univ ⊆ N := by
  obtain ⟨u, v, hu, -, hxu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hN hx
  exact ⟨u, hu, hxu rfl, fun p hp => huv ⟨hp.1, hv (mem_univ _)⟩⟩

/-- The product of two compact spaces is compact. -/
theorem compact_product [CompactSpace X] [CompactSpace Y] : CompactSpace (X × Y) :=
  inferInstance

/-- A product of finitely many compact spaces is compact.

In Lean: the product of a finite family `Z i` of compact spaces, by Mathlib's theorem of
Tychonoff, which holds for any family. -/
@[book "thm:tcpt-finite-product"]
theorem compact_finite_product {ι : Type*} [Finite ι] {Z : ι → Type*}
    [∀ i, TopologicalSpace (Z i)] [∀ i, CompactSpace (Z i)] : CompactSpace (∀ i, Z i) :=
  inferInstance

/-! ### Variants of compactness -/

/-- The limit points of the book are the points `x` with `AccPt x (𝓟 A)` in Mathlib. -/
theorem isLimitPointBook_iff_accPt (A : Set X) (x : X) :
    IsLimitPointBook A x ↔ AccPt x (𝓟 A) := by
  rw [accPt_iff_nhds]
  constructor
  · intro h U hU
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
    obtain ⟨y, hyV, hyA, hyx⟩ := h V hV hxV
    exact ⟨y, ⟨hVU hyV, hyA⟩, hyx⟩
  · intro h U hU hxU
    obtain ⟨y, ⟨hyU, hyA⟩, hyx⟩ := h U (hU.mem_nhds hxU)
    exact ⟨y, hyU, hyA, hyx⟩

/-- A topological space `X` is limit point compact when each infinite subset of `X` has a limit
point in `X`. -/
@[book "def:tcpt-limit-point-compact"]
def IsLimitPointCompactBook (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, A.Infinite → ∃ x, IsLimitPointBook A x

/-- A topological space `X` is countably compact when each countable open cover of `X` has a finite
subcover. Here a countable cover is a sequence `U : ℕ → Set X`; a finite cover repeats a set. -/
@[book "def:tcpt-countably-compact"]
def IsCountablyCompactBook (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → ⋃ n, U n = univ → ∃ t : Finset ℕ, ⋃ n ∈ t, U n = univ

/-- The countably compact spaces of the book are the spaces with `CountablyCompactSpace X` in
Mathlib. -/
theorem isCountablyCompactBook_iff : IsCountablyCompactBook X ↔ CountablyCompactSpace X := by
  rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_countable_open_cover]
  simp only [univ_subset_iff]
  rfl

/-- Let `X` be a topological space.
1. If `X` is compact or sequentially compact, then `X` is countably compact.
2. If `X` is countably compact, then `X` is limit point compact.
3. If `X` is a Hausdorff space and limit point compact, then `X` is countably compact.

Partial: The fourth part, for metric spaces, is left out. -/
@[book "thm:tcpt-variants"]
theorem compact_variants :
    (CompactSpace X → IsCountablyCompactBook X) ∧ (SeqCompactSpace X → IsCountablyCompactBook X) ∧
      (IsCountablyCompactBook X → IsLimitPointCompactBook X) ∧
        (T2Space X → IsLimitPointCompactBook X → IsCountablyCompactBook X) := by
  refine ⟨fun _ => isCountablyCompactBook_iff.mpr inferInstance, fun h => ?_, fun h A hA => ?_,
    fun _ h => ?_⟩
  · exact isCountablyCompactBook_iff.mpr
      (isCountablyCompact_univ_iff.mp (isSeqCompact_univ_iff.mpr h).isCountablyCompact)
  · obtain ⟨x, -, hx⟩ := (isCountablyCompact_univ_iff.mpr
      (isCountablyCompactBook_iff.mp h)).exists_accPt_of_infinite (subset_univ A) hA
    exact ⟨x, (isLimitPointBook_iff_accPt A x).mpr hx⟩
  · refine isCountablyCompactBook_iff.mpr (isCountablyCompact_univ_iff.mp ?_)
    refine isCountablyCompact_iff_infinite_subset_has_accPt.mpr fun B _ hB => ?_
    obtain ⟨x, hx⟩ := h B hB
    exact ⟨x, mem_univ x, (isLimitPointBook_iff_accPt B x).mp hx⟩

/-! ### Local compactness and the one-point compactification -/

/-- A topological space `X` is locally compact when each point `x` of `X` has an open set `U` and
a compact set `K` with `x ∈ U ⊆ K`. -/
@[book "def:tcpt-locally-compact"]
def IsLocallyCompactBook (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U K : Set X, IsOpen U ∧ IsCompact K ∧ x ∈ U ∧ U ⊆ K

/-- The locally compact spaces of the book are the spaces with `WeaklyLocallyCompactSpace X` in
Mathlib. -/
theorem isLocallyCompactBook_iff : IsLocallyCompactBook X ↔ WeaklyLocallyCompactSpace X := by
  constructor
  · intro h
    refine ⟨fun x => ?_⟩
    obtain ⟨U, K, hU, hK, hxU, hUK⟩ := h x
    exact ⟨K, hK, mem_of_superset (hU.mem_nhds hxU) hUK⟩
  · intro h x
    obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
    obtain ⟨U, hUK, hU, hxU⟩ := mem_nhds_iff.mp hKx
    exact ⟨U, K, hU, hK, hxU, hUK⟩

/-- On `X* = X ∪ {∞}`, a set is open when it is an open set of `X`, or when it has the form
`X* \ K` with `K` a closed compact subset of `X`. Here `X*` is `OnePoint X`. -/
@[book "def:tcpt-one-point"]
def onePointOpenBook (s : Set (OnePoint X)) : Prop :=
  (∃ U : Set X, IsOpen U ∧ s = (↑) '' U) ∨
    ∃ K : Set X, IsClosed K ∧ IsCompact K ∧ s = ((↑) '' K)ᶜ

/-- The open sets of the book are the open sets of `OnePoint X` in Mathlib. -/
theorem onePointOpenBook_iff (s : Set (OnePoint X)) : onePointOpenBook s ↔ IsOpen s := by
  constructor
  · rintro (⟨U, hU, rfl⟩ | ⟨K, hK, hK', rfl⟩)
    · exact OnePoint.isOpen_image_coe.mpr hU
    · exact OnePoint.isOpen_compl_image_coe.mpr ⟨hK, hK'⟩
  · intro hs
    by_cases h : OnePoint.infty ∈ s
    · obtain ⟨hc, hk⟩ := (OnePoint.isOpen_iff_of_mem h).mp hs
      refine Or.inr ⟨_, hc, hk, ?_⟩
      ext z
      induction z using OnePoint.rec with
      | infty => simp [h]
      | coe x => simp
    · refine Or.inl ⟨_, (OnePoint.isOpen_iff_of_notMem h).mp hs, ?_⟩
      ext z
      induction z using OnePoint.rec with
      | infty => simp [h]
      | coe x => simp

/-- Let `X` be a topological space.
1. The space `X*` is compact, and `X` is an open subspace of it.
2. If `X` is a locally compact Hausdorff space, then `X*` is a Hausdorff space.
3. Let `X` be a locally compact Hausdorff space, let `Y` be a compact Hausdorff space, and let
   `p ∈ Y`. If `h : X → Y \ {p}` is a homeomorphism, then `h` and `∞ ↦ p` give a homeomorphism
   `X* → Y`.

That the open sets form a topology is `onePointOpenBook_iff`. -/
@[book "thm:tcpt-one-point"]
theorem one_point_compactification :
    CompactSpace (OnePoint X) ∧ IsOpenEmbedding ((↑) : X → OnePoint X) ∧
      (WeaklyLocallyCompactSpace X → T2Space X → T2Space (OnePoint X)) ∧
        ∀ [CompactSpace Y] [T2Space Y] (p : Y) (h : X ≃ₜ ({p}ᶜ : Set Y)),
          ∃ e : OnePoint X ≃ₜ Y, e OnePoint.infty = p ∧ ∀ x : X, e x = h x := by
  refine ⟨inferInstance, OnePoint.isOpenEmbedding_coe, fun _ _ => inferInstance,
    fun p h => ?_⟩
  have hemb : IsEmbedding (Subtype.val ∘ h) := IsEmbedding.subtypeVal.comp h.isEmbedding
  have hr : range (Subtype.val ∘ h) = {p}ᶜ := by
    rw [h.surjective.range_comp, Subtype.range_coe]
  exact ⟨OnePoint.equivOfIsEmbeddingOfRangeEq p _ hemb hr, rfl, fun _ => rfl⟩

/-- The one-point compactification of `ℝ^n` is homeomorphic to the sphere `S^n`. Here `ℝ^n` is
`EuclideanSpace ℝ (Fin n)`, and `S^n` is the unit sphere of `ℝ^(n+1)`, not of `ℝ^n × ℝ`. -/
@[book "prop:tcpt-sphere"]
theorem one_point_sphere (n : ℕ) :
    Nonempty (OnePoint (EuclideanSpace ℝ (Fin n)) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨onePointEquivSphereOfFinrankEq (by simp)⟩

/-! ### Proper maps -/

/-- A continuous map `f : X → Y` is proper when `f⁻¹(K)` is compact for each compact set
`K ⊆ Y`. -/
@[book "def:tcpt-proper"]
def IsProperBook (f : X → Y) : Prop :=
  Continuous f ∧ ∀ K : Set Y, IsCompact K → IsCompact (f ⁻¹' K)

/-- When `Y` is a locally compact Hausdorff space, the proper maps of the book are the maps with
`IsProperMap f` in Mathlib. -/
theorem isProperBook_iff [T2Space Y] [WeaklyLocallyCompactSpace Y] (f : X → Y) :
    IsProperBook f ↔ IsProperMap f :=
  isProperMap_iff_isCompact_preimage.symm

/-- Let `f : X → Y` be proper, and let `Y` be a locally compact Hausdorff space. Then `f` is a
closed map. -/
@[book "prop:tcpt-proper-closed"]
theorem proper_closed [T2Space Y] [WeaklyLocallyCompactSpace Y] {f : X → Y}
    (hf : IsProperBook f) : IsClosedMap f :=
  ((isProperBook_iff f).mp hf).isClosedMap

end Math3.G1
