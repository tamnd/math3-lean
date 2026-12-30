/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.ModelTheory.PartialEquiv
import Math3.F8.Ch09Age

/-!
# F8 Chapter 9: amalgamation and ultrahomogeneous structures

This module ties the first two parts of Section 9.3 of the volume F8.

* The amalgamation property and Fraïssé classes.
* A countable structure is ultrahomogeneous exactly when it has the extension property for its age.
  Two countable ultrahomogeneous structures with the same age are isomorphic.

A structure is ultrahomogeneous if each isomorphism between two finitely generated substructures
extends to an automorphism. This is Mathlib's `L.IsUltrahomogeneous M`, where the isomorphism is
written as an embedding of the first substructure into `M`. Mathlib allows the empty substructure
too, and there the identity is an extension.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language CategoryTheory

universe u v w w'

variable {L : Language.{u, v}}

/-! ### Amalgamation -/

/-- **Definition (Amalgamation property).** The class `K` has the amalgamation property if for any
`A`, `B₁` and `B₂` in `K` and embeddings `f₁ : A → B₁` and `f₂ : A → B₂` there are a `C` in `K` and
embeddings `g₁ : B₁ → C` and `g₂ : B₂ → C` with `g₁ ∘ f₁ = g₂ ∘ f₂`.

Partial: The Fraïssé classes in part 2 are left out here; they are `FraiIsClass`. -/
@[book "def:frai-amalgamation"]
def FraiAmalgamation (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ A ∈ K, ∀ B₁ ∈ K, ∀ B₂ ∈ K, ∀ (f₁ : A ↪[L] B₁) (f₂ : A ↪[L] B₂),
    ∃ C ∈ K, ∃ (g₁ : B₁ ↪[L] C) (g₂ : B₂ ↪[L] C), g₁.comp f₁ = g₂.comp f₂

/-- **Definition (Fraïssé class).** Let `K` be a class of finitely generated `L`-structures, not
empty and closed under isomorphism. It is a Fraïssé class if it has countably many isomorphism types
and the hereditary, joint embedding and amalgamation properties.

In Lean: `FraiPieces K` has the hypotheses on `K` in the first sentence.

Partial: The amalgamation property in part 1 is left out here; it is `FraiAmalgamation`. -/
@[book "def:frai-amalgamation"]
structure FraiIsClass (K : Set (Bundled.{w} L.Structure)) : Prop where
  /-- The members are finitely generated, and the class is closed under isomorphism. -/
  pieces : FraiPieces K
  /-- There are countably many isomorphism types. -/
  countableTypes : FraiCountableTypes K
  /-- The hereditary property. -/
  hereditary : FraiHereditary K
  /-- The joint embedding property. -/
  jointEmbedding : FraiJointEmbedding K
  /-- The amalgamation property. -/
  amalgamation : FraiAmalgamation K

/-! ### The extension property -/

/-- The structure `M` has the extension property for the class `K` if, whenever `S ⊆ B` are in `K`
and `f` is an embedding of `S` into `M`, there is an embedding of `B` into `M` that extends `f`. -/
def FraiExtends (K : Set (Bundled.{w} L.Structure)) (M : Type w') [L.Structure M] : Prop :=
  ∀ B ∈ K, ∀ S : L.Substructure B, (⟨S, inferInstance⟩ : Bundled.{w} L.Structure) ∈ K →
    ∀ f : S ↪[L] M, ∃ g : B ↪[L] M, g.comp S.subtype = f

/-- The extension property for an embedding `i : A → B` in place of an inclusion. -/
theorem frai_extends_embedding {K : Set (Bundled.{w} L.Structure)} (hK : FraiPieces K)
    {M : Type w'} [L.Structure M] (h : FraiExtends K M) {A B : Bundled.{w} L.Structure}
    (hA : A ∈ K) (hB : B ∈ K) (i : A ↪[L] B) (f : A ↪[L] M) : ∃ g : B ↪[L] M, g.comp i = f := by
  obtain ⟨g, hg⟩ := h B hB i.toHom.range (hK.iso A hA _ ⟨i.equivRange⟩)
    (f.comp i.equivRange.symm.toEmbedding)
  refine ⟨g, ?_⟩
  ext x
  have h1 := DFunLike.congr_fun hg (i.equivRange x)
  have h2 : f (i.equivRange.symm (i.equivRange x)) = f x :=
    congrArg f (i.equivRange.symm_apply_apply x)
  exact h1.trans h2

/-- One step of the back and forth. If the age of `N` is contained in the age of `M`, and `M` has
the extension property for its age, then an isomorphism between finitely generated substructures of
`N` and `M` can take one more element of `N` into its domain. -/
theorem frai_extensionPair {N M : Type w} [L.Structure N] [L.Structure M]
    (hsub : fraiAge L N ⊆ fraiAge L M) (h : FraiExtends (fraiAge L M) M) :
    L.IsExtensionPair N M := by
  rintro ⟨f, hf⟩ m
  let S := f.dom ⊔ Substructure.closure L {m}
  have hle : f.dom ≤ S := le_sup_left
  have hm : m ∈ S := Substructure.subset_closure.trans (le_sup_right : _ ≤ S) (Set.mem_singleton m)
  have hS : S.FG := hf.sup (Substructure.fg_closure_singleton _)
  have hSM : (⟨S, inferInstance⟩ : Bundled.{w} L.Structure) ∈ fraiAge L M :=
    hsub ⟨⟨⟨m, hm⟩⟩, (Substructure.fg_iff_structure_fg S).1 hS, ⟨S.subtype⟩⟩
  obtain ⟨g, hg⟩ : ∃ g : S ↪[L] M,
      g.comp (Substructure.inclusion hle) = f.cod.subtype.comp f.toEquiv.toEmbedding := by
    rcases isEmpty_or_nonempty f.dom with he | he
    · obtain ⟨-, -, ⟨g⟩⟩ := hSM
      exact ⟨g, Embedding.ext fun x => he.elim x⟩
    · have hne : Nonempty M := he.map fun x => f.toEquiv x
      have hD : (⟨f.dom, inferInstance⟩ : Bundled.{w} L.Structure) ∈ fraiAge L M :=
        hsub ⟨he, (Substructure.fg_iff_structure_fg _).1 hf, ⟨f.dom.subtype⟩⟩
      exact frai_extends_embedding (frai_age_pieces L M) h hD hSM (Substructure.inclusion hle) _
  refine ⟨⟨⟨S, g.toHom.range, g.equivRange⟩, hS⟩, hm, ⟨hle, ?_⟩⟩
  ext x
  exact DFunLike.congr_fun hg x

section Lemma

variable (M : Type w) [L.Structure M] [Countable M]

omit [Countable M] in
/-- An ultrahomogeneous structure has the extension property for its age. -/
theorem frai_ultrahomogeneous_extends (h : L.IsUltrahomogeneous M) :
    FraiExtends (fraiAge L M) M := by
  rintro B ⟨_, _, hB⟩ S ⟨_, hS, _⟩ f
  obtain ⟨g, hg⟩ := h.extend_embedding hS f S.subtype
  exact ⟨g, hg.symm⟩

/-- **Lemma (Ultrahomogeneous means the extension property).** Let `M` be a countable structure.

1. `M` is ultrahomogeneous if and only if it has the extension property for `Age(M)`.
2. Let `N` be a countable structure with `Age(N) ⊆ Age(M)`, and let `M` have the extension property
   for `Age(M)`. Then `N` has an embedding into `M`.
3. If `M` and `N` are countable and ultrahomogeneous with the same age, then they are isomorphic.

In Lean: ultrahomogeneous is Mathlib's `L.IsUltrahomogeneous`, and `M` and `N` belong to one
universe, since their ages are compared. -/
@[book "lem:frai-extension-homogeneous"]
theorem frai_extension_homogeneous :
    (L.IsUltrahomogeneous M ↔ FraiExtends (fraiAge L M) M) ∧
    (∀ (N : Type w) [L.Structure N] [Countable N] [Nonempty N],
      fraiAge L N ⊆ fraiAge L M → FraiExtends (fraiAge L M) M → Nonempty (N ↪[L] M)) ∧
    ∀ (N : Type w) [L.Structure N] [Countable N] [Nonempty N],
      L.IsUltrahomogeneous M → L.IsUltrahomogeneous N → fraiAge L M = fraiAge L N →
        Nonempty (M ≃[L] N) := by
  have start : ∀ (N : Type w) [L.Structure N] [Nonempty N], fraiAge L N ⊆ fraiAge L M →
      Nonempty (L.FGEquiv N M) := by
    intro N _ _ hsub
    obtain ⟨n⟩ := ‹Nonempty N›
    let S := Substructure.closure L ({n} : Set N)
    have hn : n ∈ S := Substructure.subset_closure rfl
    have hS : S.FG := Substructure.fg_closure_singleton n
    obtain ⟨-, -, ⟨g⟩⟩ : (⟨S, inferInstance⟩ : Bundled.{w} L.Structure) ∈ fraiAge L M :=
      hsub ⟨⟨⟨n, hn⟩⟩, (Substructure.fg_iff_structure_fg S).1 hS, ⟨S.subtype⟩⟩
    exact ⟨⟨⟨S, g.toHom.range, g.equivRange⟩, hS⟩⟩
  refine ⟨⟨frai_ultrahomogeneous_extends M, fun h => ?_⟩, fun N _ _ _ hsub h => ?_,
    fun N _ _ _ hM hN hage => ?_⟩
  · exact (isUltrahomogeneous_iff_IsExtensionPair Structure.cg_of_countable).2
      (frai_extensionPair subset_rfl h)
  · obtain ⟨p⟩ := start N hsub
    obtain ⟨f, -⟩ := embedding_from_cg Structure.cg_of_countable p (frai_extensionPair hsub h)
    exact ⟨f⟩
  · obtain ⟨p⟩ := start N hage.symm.subset
    obtain ⟨f, -⟩ := equiv_between_cg Structure.cg_of_countable Structure.cg_of_countable p
      (frai_extensionPair hage.symm.subset (frai_ultrahomogeneous_extends M hM))
      (frai_extensionPair hage.subset (frai_ultrahomogeneous_extends N hN))
    exact ⟨f.symm⟩

end Lemma

end Math3.F8
