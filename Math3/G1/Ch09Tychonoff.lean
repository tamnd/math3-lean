/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
import Mathlib.Topology.Compactification.StoneCech
import Math3.G1.Ch07UrysohnTietze

/-!
# G1 Chapter 9: Tychonoff's Theorem

The statements of Chapter 9 of G1 Topology. A completely regular space of the book is a space with
`IsCompletelyRegularBook X` from Chapter 7.

These statements are not stated here: the box topology `prop:tych-box`, the choice function of
Kelley `thm:tych-kelley`, the homeomorphism of the Cantor cube `{0, 1}^ℕ` with the Cantor set in
`thm:tych-cantor-cube`, and the space `βℕ` in `thm:tych-beta-n` and `prop:tych-beta-n-size`.
-/

universe u

namespace Math3.G1

open Set Filter Topology TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- **Tychonoff's theorem.** A product of compact spaces is compact. -/
@[book "thm:tych-tychonoff"]
theorem tychonoff {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, CompactSpace (X i)] : CompactSpace (∀ i, X i) :=
  inferInstance

/-- A filter `F` on a product converges to `x` exactly when its image under each projection
converges to `x i`. -/
@[book "lem:tych-projection"]
theorem pi_le_nhds_iff {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (F : Filter (∀ i, X i)) (x : ∀ i, X i) :
    F ≤ 𝓝 x ↔ ∀ i, map (fun y => y i) F ≤ 𝓝 (x i) := by
  rw [nhds_pi, Filter.le_pi]
  exact Iff.rfl

/-- A product of Hausdorff spaces is a Hausdorff space. -/
@[book "prop:tych-hausdorff-product"]
theorem hausdorff_product {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] : T2Space (∀ i, X i) :=
  inferInstance

/-- **Alexander's subbasis theorem.** Let `S` be a subbasis of the topology of `X`. If each cover
of `X` by members of `S` has a finite subcover, then `X` is compact. -/
@[book "thm:tych-alexander"]
theorem alexander {S : Set (Set X)} (hS : ‹TopologicalSpace X› = generateFrom S)
    (h : ∀ P ⊆ S, ⋃₀ P = univ → ∃ Q ⊆ P, Q.Finite ∧ ⋃₀ Q = univ) : CompactSpace X :=
  compactSpace_generateFrom hS h

/-- The Cantor cube `{0, 1}^J` is the product of copies of the discrete space `Bool`, one for each
`j : J`. -/
@[book "def:tych-cantor-cube"]
abbrev CantorCubeBook (J : Type*) : Type _ :=
  J → Bool

/-- Each Cantor cube is a compact Hausdorff space.

Partial: The homeomorphism of `{0, 1}^ℕ` with the Cantor set is left out. -/
@[book "thm:tych-cantor-cube"]
theorem cantor_cube (J : Type*) : CompactSpace (CantorCubeBook J) ∧ T2Space (CantorCubeBook J) :=
  ⟨inferInstance, inferInstance⟩

/-- **The theorem of de Bruijn and Erdős.** If each finite subgraph of a graph `G` has a
`k`-colouring, then `G` has a `k`-colouring. A finite subgraph here is a subgraph with a finite
set of vertices. Each such subgraph lies in the subgraph on its set of vertices, so this is the
condition of the book. -/
@[book "thm:tych-de-bruijn-erdos"]
theorem de_bruijn_erdos {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (h : ∀ G' : G.Subgraph, G'.verts.Finite → G'.coe.Colorable k) : G.Colorable k :=
  SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom (F := SimpleGraph.completeGraph (Fin k))
    fun G' hG' => (h G' hG').some

/-- A Stone-Čech compactification of `X` is a compact Hausdorff space `K` with an embedding
`ι : X → K` with dense image, such that each continuous map `f : X → Z` to a compact Hausdorff
space has a unique continuous extension `g : K → Z` with `g ∘ ι = f`. -/
@[book "def:tych-stone-cech"]
def IsStoneCechBook {X : Type u} [TopologicalSpace X] {K : Type u} [TopologicalSpace K]
    (ι : X → K) : Prop :=
  CompactSpace K ∧ T2Space K ∧ IsEmbedding ι ∧ DenseRange ι ∧
    ∀ (Z : Type u) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (f : X → Z), Continuous f →
      ∃! g : K → Z, Continuous g ∧ g ∘ ι = f

/-- Each completely regular space `X` has a Stone-Čech compactification, `StoneCech X` of Mathlib.
-/
theorem stone_cech {X : Type u} [TopologicalSpace X] (hX : IsCompletelyRegularBook X) :
    IsStoneCechBook (stoneCechUnit : X → StoneCech X) := by
  obtain ⟨_, _⟩ := isCompletelyRegularBook_iff.mp hX
  have : T35Space X := ⟨⟩
  refine ⟨inferInstance, inferInstance, isEmbedding_stoneCechUnit, denseRange_stoneCechUnit,
    fun Z _ _ _ f hf => ⟨stoneCechExtend hf, ⟨continuous_stoneCechExtend hf,
      stoneCechExtend_extends hf⟩, fun g hg => ?_⟩⟩
  exact stoneCech_hom_ext hg.1 (continuous_stoneCechExtend hf)
    (hg.2.trans (stoneCechExtend_extends hf).symm)

/-- Each completely regular space `X` has a Stone-Čech compactification. If `(βX, ι)` and
`(β'X, ι')` are two of them, then there is a homeomorphism `h : βX → β'X` with `h ∘ ι = ι'`.

In Lean: the first one is `StoneCech X` of Mathlib. -/
@[book "thm:tych-stone-cech"]
theorem stone_cech_exists_unique {X : Type u} [TopologicalSpace X]
    (hX : IsCompletelyRegularBook X) :
    IsStoneCechBook (stoneCechUnit : X → StoneCech X) ∧
    ∀ {K K' : Type u} [TopologicalSpace K] [TopologicalSpace K'] (ι : X → K) (ι' : X → K'),
      IsStoneCechBook ι → IsStoneCechBook ι' → ∃ h : K ≃ₜ K', h ∘ ι = ι' := by
  refine ⟨stone_cech hX, fun {K K'} _ _ ι ι' h₁ h₂ => ?_⟩
  obtain ⟨hK, hK2, he, -, hu⟩ := h₁
  obtain ⟨hK', hK2', he', -, hu'⟩ := h₂
  obtain ⟨f, ⟨hf, hfι⟩, -⟩ := hu K' ι' he'.continuous
  obtain ⟨g, ⟨hg, hgι⟩, -⟩ := hu' K ι he.continuous
  have h1 : g ∘ f = id :=
    (hu K ι he.continuous).unique ⟨hg.comp hf, by rw [Function.comp_assoc, hfι, hgι]⟩
      ⟨continuous_id, Function.id_comp ι⟩
  have h2 : f ∘ g = id :=
    (hu' K' ι' he'.continuous).unique ⟨hf.comp hg, by rw [Function.comp_assoc, hgι, hfι]⟩
      ⟨continuous_id, Function.id_comp ι'⟩
  exact ⟨{ toFun := f
           invFun := g
           left_inv := fun x => congrFun h1 x
           right_inv := fun y => congrFun h2 y
           continuous_toFun := hf
           continuous_invFun := hg }, hfι⟩

end Math3.G1
