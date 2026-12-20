/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Bases
import Mathlib.Topology.Homeomorph.Lemmas
import Math3.Core

/-!
# G1 Chapter 2: Continuous Maps and Homeomorphisms

The statements of Chapter 2 of G1 Topology. The book form of each notion is a definition here,
with a proof that it agrees with Mathlib where Mathlib has the notion: `Continuous`,
`ContinuousAt`, `IsHomeomorph`, `IsOpenMap` and `IsClosedMap`. The initial topology of a family of
maps is `⨅ i, TopologicalSpace.induced (f i) _` in Mathlib, and the final topology is
`⨆ i, TopologicalSpace.coinduced (g i) _`.

These statements are not stated here: the pasting lemma `thm:tmap-pasting`, the stereographic
projection `prop:tmap-stereographic`, and the agreement of the initial topology of
`def:tmap-initial` with the topology of Mathlib.
-/

namespace Math3.G1

open Set Filter Topology TopologicalSpace Function

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-! ### Continuity -/

/-- A map `f : X → Y` is continuous when `f⁻¹(V)` is open in `X` for each open set `V` of `Y`. -/
@[book "def:tmap-continuous"]
def IsContinuousBook (f : X → Y) : Prop :=
  ∀ V, IsOpen V → IsOpen (f ⁻¹' V)

/-- The continuous maps of the book are the maps with `Continuous f` in Mathlib. -/
theorem isContinuousBook_iff (f : X → Y) : IsContinuousBook f ↔ Continuous f :=
  continuous_def.symm

/-- A map `f : X → Y` is continuous at `x ∈ X` when for each neighbourhood `V` of `f(x)` there is
a neighbourhood `U` of `x` with `f(U) ⊆ V`. -/
@[book "def:tmap-continuous-at"]
def IsContinuousAtBook (f : X → Y) (x : X) : Prop :=
  ∀ V ∈ 𝓝 (f x), ∃ U ∈ 𝓝 x, f '' U ⊆ V

/-- Continuity at a point of the book is `ContinuousAt f x` of Mathlib. -/
theorem isContinuousAtBook_iff (f : X → Y) (x : X) : IsContinuousAtBook f x ↔ ContinuousAt f x := by
  refine ⟨fun h => tendsto_def.mpr fun V hV => ?_, fun h V hV => ?_⟩
  · obtain ⟨U, hU, hUV⟩ := h V hV
    exact mem_of_superset hU (image_subset_iff.mp hUV)
  · exact ⟨f ⁻¹' V, h hV, image_preimage_subset f V⟩

/-- For a map `f : X → Y` these statements are equivalent:

1. the map `f` is continuous;
2. the preimage of each closed set of `Y` is closed in `X`;
3. the map `f` is continuous at each point of `X`;
4. for a basis `ℬ` of the topology of `Y`, each set `f⁻¹(B)` with `B ∈ ℬ` is open. -/
@[book "thm:tmap-equivalent-forms"]
theorem continuous_equivalent_forms (f : X → Y) (B : Set (Set Y)) (hB : IsTopologicalBasis B) :
    (Continuous f ↔ ∀ s, IsClosed s → IsClosed (f ⁻¹' s)) ∧
      (Continuous f ↔ ∀ x, ContinuousAt f x) ∧
        (Continuous f ↔ ∀ b ∈ B, IsOpen (f ⁻¹' b)) :=
  ⟨continuous_iff_isClosed, continuous_iff_continuousAt, hB.continuous_iff⟩

/-- Each constant map `X → Y` and the identity map of `X` are continuous. If `f : X → Y` and
`g : Y → Z` are continuous, then so is `g ∘ f`. -/
@[book "prop:tmap-composition"]
theorem continuous_const_id_comp (y : Y) :
    Continuous (fun _ : X => y) ∧ Continuous (id : X → X) ∧
      ∀ f : X → Y, ∀ g : Y → Z, Continuous f → Continuous g → Continuous (g ∘ f) :=
  ⟨continuous_const, continuous_id, fun _ _ hf hg => hg.comp hf⟩

/-- Let `𝒮` be a subbasis of the topology of `Y`. A map `f : X → Y` is continuous exactly when
`f⁻¹(S)` is open for each `S ∈ 𝒮`.

In Lean: the topology of `Y` is `generateFrom S`. -/
@[book "prop:tmap-subbasis-test"]
theorem continuous_subbasis_test {W : Type*} (S : Set (Set W)) (f : X → W) :
    Continuous[_, generateFrom S] f ↔ ∀ s ∈ S, IsOpen (f ⁻¹' s) :=
  continuous_generateFrom_iff

/-! ### Homeomorphisms and open maps -/

/-- A homeomorphism `f : X → Y` is a bijection such that `f` and its inverse `f⁻¹` are
continuous.

In Lean: the inverse is a map `g` with `g ∘ f = id` and `f ∘ g = id`. -/
@[book "def:tmap-homeomorphism"]
def IsHomeomorphBook (f : X → Y) : Prop :=
  Bijective f ∧ Continuous f ∧ ∃ g : Y → X, LeftInverse g f ∧ RightInverse g f ∧ Continuous g

/-- The homeomorphisms of the book are the maps with `IsHomeomorph f` in Mathlib. -/
theorem isHomeomorphBook_iff (f : X → Y) : IsHomeomorphBook f ↔ IsHomeomorph f := by
  rw [isHomeomorph_iff_exists_inverse]
  constructor
  · rintro ⟨-, hf, hg⟩
    exact ⟨hf, hg⟩
  · rintro ⟨hf, g, hl, hr, hg⟩
    exact ⟨⟨hl.injective, hr.surjective⟩, hf, g, hl, hr, hg⟩

/-- A map `f : X → Y` is an embedding when it is injective and continuous, and the bijection
`f : X → f(X)` is a homeomorphism, with the subspace topology on `f(X)`.

In Lean: the bijection onto the image is `Set.rangeFactorization f`. -/
@[book "def:tmap-embedding"]
def IsEmbeddingBook (f : X → Y) : Prop :=
  Injective f ∧ Continuous f ∧ IsHomeomorphBook (rangeFactorization f)

/-- A map `f : X → Y` is an open map when `f(U)` is open in `Y` for each open set `U` of `X`. -/
@[book "def:tmap-open-map"]
def IsOpenMapBook (f : X → Y) : Prop :=
  ∀ U, IsOpen U → IsOpen (f '' U)

/-- The open maps of the book are the maps with `IsOpenMap f` in Mathlib. -/
theorem isOpenMapBook_iff (f : X → Y) : IsOpenMapBook f ↔ IsOpenMap f :=
  Iff.rfl

/-- A map `f : X → Y` is a closed map when `f(F)` is closed in `Y` for each closed set `F` of
`X`. -/
@[book "def:tmap-closed-map"]
def IsClosedMapBook (f : X → Y) : Prop :=
  ∀ F, IsClosed F → IsClosed (f '' F)

/-- The closed maps of the book are the maps with `IsClosedMap f` in Mathlib. -/
theorem isClosedMapBook_iff (f : X → Y) : IsClosedMapBook f ↔ IsClosedMap f :=
  Iff.rfl

/-- For a continuous bijection `f : X → Y` these are equivalent: `f` is a homeomorphism; `f` is
open; `f` is closed. -/
@[book "prop:tmap-open-bijection"]
theorem continuous_bijection_homeomorph (f : X → Y) (hf : Continuous f) (hb : Bijective f) :
    (IsHomeomorph f ↔ IsOpenMap f) ∧ (IsHomeomorph f ↔ IsClosedMap f) :=
  ⟨⟨fun h => h.isOpenMap, fun h => ⟨hf, h, hb⟩⟩,
    ⟨fun h => h.isClosedMap, fun h =>
      isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨hf, h, hb⟩⟩⟩

/-! ### Initial and final topologies -/

/-- Let `X` be a set and let `f_i : X → Y_i`, for `i ∈ I`, be maps into topological spaces. The
initial topology on `X` is the topology generated by the subbasis of the sets `f_i⁻¹(V)`, for
`i ∈ I` and `V` open in `Y_i`.

In Lean: the definition is the subbasis, and the topology is `generateFrom (initialSubbasisBook f)`.
-/
@[book "def:tmap-initial"]
def initialSubbasisBook {W : Type*} {ι : Type*} {Yi : ι → Type*} [∀ i, TopologicalSpace (Yi i)]
    (f : ∀ i, W → Yi i) : Set (Set W) :=
  {s | ∃ i V, IsOpen V ∧ s = f i ⁻¹' V}

/-- Let `X` have the initial topology of the maps `f_i : X → Y_i`. A map `g : Z → X` is continuous
exactly when each composite `f_i ∘ g` is continuous. -/
@[book "thm:tmap-initial-universal"]
theorem initial_universal {W : Type*} {ι : Type*} {Yi : ι → Type*}
    [∀ i, TopologicalSpace (Yi i)] (f : ∀ i, W → Yi i) (g : Z → W) :
    Continuous[_, generateFrom (initialSubbasisBook f)] g ↔ ∀ i, Continuous (f i ∘ g) := by
  rw [continuous_generateFrom_iff]
  constructor
  · intro h i
    rw [continuous_def]
    exact fun V hV => h _ ⟨i, V, hV, rfl⟩
  · rintro h s ⟨i, V, hV, rfl⟩
    exact (h i).isOpen_preimage V hV

/-- Let `Y` be a set and let `g_i : X_i → Y`, for `i ∈ I`, be maps from topological spaces. The
final topology on `Y` has as its open sets the sets `V ⊆ Y` for which `g_i⁻¹(V)` is open in `X_i`
for each `i`.

In Lean: the definition is the family of the open sets. They are the open sets of the topology
`⨆ i, coinduced (g i) _` of Mathlib by `final_isOpen_iff`. -/
@[book "def:tmap-final"]
def finalOpenBook {W : Type*} {ι : Type*} {Xi : ι → Type*} [∀ i, TopologicalSpace (Xi i)]
    (g : ∀ i, Xi i → W) : Set (Set W) :=
  {V | ∀ i, IsOpen (g i ⁻¹' V)}

/-- The open sets of `⨆ i, coinduced (g i) _` are the open sets of the final topology. -/
theorem final_isOpen_iff {W : Type*} {ι : Type*} {Xi : ι → Type*} [∀ i, TopologicalSpace (Xi i)]
    (g : ∀ i, Xi i → W) (V : Set W) :
    IsOpen[⨆ i, coinduced (g i) inferInstance] V ↔ V ∈ finalOpenBook g := by
  simp only [isOpen_iSup_iff, isOpen_coinduced, finalOpenBook, mem_ofPred_eq]

/-- Let `Y` have the final topology of the maps `g_i : X_i → Y`. A map `h : Y → Z` is continuous
exactly when each composite `h ∘ g_i` is continuous. -/
@[book "thm:tmap-final-universal"]
theorem final_universal {W : Type*} {ι : Type*} {Xi : ι → Type*} [∀ i, TopologicalSpace (Xi i)]
    (g : ∀ i, Xi i → W) (h : W → Z) :
    Continuous[⨆ i, coinduced (g i) inferInstance, _] h ↔ ∀ i, Continuous (h ∘ g i) := by
  simp only [continuous_iSup_dom, continuous_coinduced_dom]

/-- Let `f : X → Y` be continuous at `x`, and let `x_n → x` in `X`. Then `f(x_n) → f(x)`. -/
@[book "prop:tmap-sequential"]
theorem continuousAt_sequential (f : X → Y) (x : X) (hf : ContinuousAt f x) (u : ℕ → X)
    (hu : Tendsto u atTop (𝓝 x)) : Tendsto (f ∘ u) atTop (𝓝 (f x)) :=
  hf.tendsto.comp hu

end Math3.G1
