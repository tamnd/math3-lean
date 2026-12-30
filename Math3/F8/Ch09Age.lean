/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.ModelTheory.Fraisse
import Math3.F8.Ch01Structures

/-!
# F8 Chapter 9: the finite pieces of a structure

This module ties Section 9.2 of the volume F8.

* The age of a structure, the hereditary property and the joint embedding property.
* A class of finitely generated structures with countably many isomorphism types is the age of a
  countable structure exactly when it has both properties.

The structures of the book are not empty. Mathlib's `L.age M` can contain the empty structure, so
the age is defined here again, with nonempty members only.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language CategoryTheory

universe u v w w'

/-! ### The age -/

/-- **Definition (Age).** The age of a structure `M` is the class of all finitely generated
`L`-structures that have an embedding into `M`.

In Lean: the members are bundled structures in the universe of `M`, and they are not empty, which is
the convention of the book for all structures. -/
@[book "def:frai-age"]
def fraiAge (L : Language.{u, v}) (M : Type w) [L.Structure M] : Set (Bundled.{w} L.Structure) :=
  {A | Nonempty A ∧ Structure.FG L A ∧ Nonempty (A ↪[L] M)}

variable {L : Language.{u, v}}

/-- The standing hypotheses on a class of the chapter: its members are finitely generated structures
that are not empty, and the class is not empty and closed under isomorphism. -/
structure FraiPieces (K : Set (Bundled.{w} L.Structure)) : Prop where
  /-- The class has a member. -/
  exists_mem : K.Nonempty
  /-- No member is empty. -/
  nonempty : ∀ A ∈ K, Nonempty A
  /-- Each member is finitely generated. -/
  fg : ∀ A ∈ K, Structure.FG L A
  /-- A structure that is isomorphic to a member is a member. -/
  iso : ∀ A ∈ K, ∀ B : Bundled.{w} L.Structure, Nonempty (A ≃[L] B) → B ∈ K

/-- A class has countably many isomorphism types if some countable subclass contains a structure
isomorphic to each member. -/
def FraiCountableTypes (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∃ S ⊆ K, S.Countable ∧ ∀ A ∈ K, ∃ B ∈ S, Nonempty (A ≃[L] B)

/-- **Definition (Hereditary property).** The class `K` has the hereditary property if each finitely
generated substructure of a member of `K` is in `K`.

In Lean: the substructure is not empty, which is the convention of the book.

Partial: The joint embedding property in part 2 is left out here; it is `FraiJointEmbedding`. -/
@[book "def:frai-hp-jep"]
def FraiHereditary (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ A ∈ K, ∀ S : L.Substructure A, Nonempty S → S.FG →
    (⟨S, inferInstance⟩ : Bundled.{w} L.Structure) ∈ K

/-- **Definition (Joint embedding property).** The class `K` has the joint embedding property if for
any `A` and `B` in `K` there is a `C` in `K` into which both `A` and `B` have an embedding.

Partial: The hereditary property in part 1 is left out here; it is `FraiHereditary`. -/
@[book "def:frai-hp-jep"]
def FraiJointEmbedding (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ A ∈ K, ∀ B ∈ K, ∃ C ∈ K, Nonempty (A ↪[L] C) ∧ Nonempty (B ↪[L] C)

/-! ### The properties of an age -/

/-- With the hereditary property, a finitely generated structure that embeds into a member is a
member. -/
theorem frai_mem_of_embedding {K : Set (Bundled.{w} L.Structure)} (hK : FraiPieces K)
    (hh : FraiHereditary K) {A B : Bundled.{w} L.Structure} (hA : Nonempty A)
    (hfg : Structure.FG L A) (hB : B ∈ K) (f : A ↪[L] B) : A ∈ K := by
  have h1 : Nonempty f.toHom.range := hA.map f.equivRange
  exact hK.iso _ (hh B hB f.toHom.range h1 (hfg.range f.toHom)) A ⟨f.equivRange.symm⟩

/-- A class with countably many isomorphism types has a sequence of members that contains each
type. -/
theorem frai_types_seq {K : Set (Bundled.{w} L.Structure)} (hK : FraiPieces K)
    (hc : FraiCountableTypes K) : ∃ B : ℕ → Bundled.{w} L.Structure,
      (∀ n, B n ∈ K) ∧ ∀ A ∈ K, ∃ n, Nonempty (A ≃[L] B n) := by
  obtain ⟨S, hS, hSc, hSK⟩ := hc
  obtain ⟨A₀, hA₀⟩ := hK.exists_mem
  obtain ⟨B₀, hB₀, _⟩ := hSK A₀ hA₀
  obtain ⟨B, hB⟩ := hSc.exists_eq_range ⟨B₀, hB₀⟩
  refine ⟨B, fun n => hS (hB ▸ ⟨n, rfl⟩), fun A hA => ?_⟩
  obtain ⟨C, hC, e⟩ := hSK A hA
  rw [hB] at hC
  obtain ⟨n, rfl⟩ := hC
  exact ⟨n, e⟩

section Age

variable (L) (M : Type w) [L.Structure M]

/-- The age of a structure satisfies the standing hypotheses. -/
theorem frai_age_pieces [Nonempty M] : FraiPieces (fraiAge L M) where
  exists_mem := by
    obtain ⟨m⟩ := ‹Nonempty M›
    let S := Substructure.closure L ({m} : Set M)
    have hm : m ∈ S := Substructure.subset_closure rfl
    exact ⟨Bundled.of S, ⟨⟨m, hm⟩⟩,
      (Substructure.fg_iff_structure_fg S).1 (Substructure.fg_closure_singleton m), ⟨S.subtype⟩⟩
  nonempty A hA := hA.1
  fg A hA := hA.2.1
  iso A hA B hB := by
    obtain ⟨e⟩ := hB
    obtain ⟨h1, h2, ⟨f⟩⟩ := hA
    exact ⟨h1.map e, e.fg_iff.1 h2, ⟨f.comp e.symm.toEmbedding⟩⟩

/-- The age of a structure has the hereditary property. -/
theorem frai_age_hereditary : FraiHereditary (fraiAge L M) := by
  rintro A ⟨_, _, ⟨f⟩⟩ S hS hfg
  exact ⟨hS, (Substructure.fg_iff_structure_fg S).1 hfg, ⟨f.comp S.subtype⟩⟩

/-- The age of a structure has the joint embedding property. -/
theorem frai_age_jointEmbedding : FraiJointEmbedding (fraiAge L M) := by
  rintro A ⟨hA, hA1⟩ B ⟨_, hB1⟩
  obtain ⟨C, hC, ⟨f⟩, ⟨g⟩⟩ := age.jointEmbedding M A hA1 B hB1
  exact ⟨C, ⟨hA.map f, hC⟩, ⟨f⟩, ⟨g⟩⟩

/-- The age of a countable structure has countably many isomorphism types. -/
theorem frai_age_countableTypes [Countable M] : FraiCountableTypes (fraiAge L M) := by
  classical
  let F : Finset M → Bundled.{w} L.Structure :=
    fun X => Bundled.of (Substructure.closure L (X : Set M))
  refine ⟨Set.range F ∩ fraiAge L M, Set.inter_subset_right,
    (Set.countable_range F).mono Set.inter_subset_left, fun A hA => ?_⟩
  obtain ⟨h1, h2, ⟨f⟩⟩ := hA
  obtain ⟨X, hX⟩ := h2.range f.toHom
  have e : A ≃[L] F X := by
    change A ≃[L] Substructure.closure L (X : Set M)
    rw [hX]
    exact f.equivRange
  exact ⟨F X, ⟨⟨X, rfl⟩, h1.map e, e.fg_iff.1 h2, ⟨f.comp e.symm.toEmbedding⟩⟩, ⟨e⟩⟩

end Age

/-! ### Unions of chains -/

/-- The union of a chain of embeddings of countable structures. Each embedding of a finitely
generated structure into the union goes through one member of the chain. -/
theorem frai_chain [Countable (Σ l, L.Functions l)] (G : ℕ → Bundled.{w} L.Structure)
    (f : ∀ n, G n ↪[L] G (n + 1)) (h0 : Nonempty (G 0)) (hc : ∀ n, Countable (G n)) :
    ∃ (M : Bundled.{w} L.Structure) (j : ∀ n, G n ↪[L] M), Nonempty M ∧ Countable M ∧
      (∀ n x, j (n + 1) (f n x) = j n x) ∧
      ∀ (A : Type w) [L.Structure A], Structure.FG L A → ∀ g : A ↪[L] M,
        ∃ (n : ℕ) (h : A ↪[L] G n), (j n).comp h = g := by
  let G' : ℕ → Type w := fun n => G n
  let F : ∀ m n, m ≤ n → G' m ↪[L] G' n := DirectedSystem.natLERec f
  let j : ∀ n, G' n ↪[L] Language.DirectLimit G' F :=
    DirectLimit.of L ℕ G' F
  refine ⟨Bundled.of (Language.DirectLimit G' F), j, h0.map (j 0), ?_, fun n x => ?_, ?_⟩
  · exact Structure.cg_iff_countable.1 (DirectLimit.cg _ fun n => Structure.cg_of_countable)
  · have h1 : F n (n + 1) n.le_succ x = f n x := by
      change DirectedSystem.natLERec f n (n + 1) n.le_succ x = f n x
      rw [DirectedSystem.coe_natLERec]
      exact Nat.leRecOn_succ' (motive := G') x
    rw [← h1]
    exact DirectLimit.of_f
  · intro A _ hA g
    obtain ⟨n, T, hT⟩ := DirectLimit.exists_fg_substructure_in_Sigma g.toHom.range
      (hA.range g.toHom)
    have h1 : g.toHom.range ≤ (j n).toHom.range := by
      rw [← hT]
      exact Hom.map_le_range
    refine ⟨n, (j n).equivRange.symm.toEmbedding.comp
      ((Substructure.inclusion h1).comp g.equivRange.toEmbedding), ?_⟩
    ext x
    have h2 := congrArg Subtype.val ((j n).equivRange.apply_symm_apply
      (Substructure.inclusion h1 (g.equivRange x)))
    exact h2

/-! ### Which classes are ages -/

/-- **Theorem (Which classes are ages).** Let `K` be a class of finitely generated `L`-structures,
not empty and closed under isomorphism, with countably many isomorphism types. Then `K` is the age
of a countable structure if and only if `K` has the hereditary property and the joint embedding
property.

In Lean: it is enough that `L` has countably many function symbols and constants. -/
@[book "thm:frai-age"]
theorem frai_age [Countable (Σ l, L.Functions l)] (K : Set (Bundled.{w} L.Structure))
    (hK : FraiPieces K) (hc : FraiCountableTypes K) :
    (∃ M : Bundled.{w} L.Structure, Nonempty M ∧ Countable M ∧ fraiAge L M = K) ↔
      FraiHereditary K ∧ FraiJointEmbedding K := by
  constructor
  · rintro ⟨M, _, _, rfl⟩
    exact ⟨frai_age_hereditary L M, frai_age_jointEmbedding L M⟩
  rintro ⟨hh, hj⟩
  obtain ⟨B, hB, hBK⟩ := frai_types_seq hK hc
  have hnext : ∀ (n : ℕ) (C : K), ∃ D : K,
      Nonempty (C.1 ↪[L] D.1) ∧ Nonempty (B (n + 1) ↪[L] D.1) := by
    intro n C
    obtain ⟨D, hD, h1, h2⟩ := hj C.1 C.2 (B (n + 1)) (hB _)
    exact ⟨⟨D, hD⟩, h1, h2⟩
  obtain ⟨G, hG0, hG⟩ : ∃ G : ℕ → K, G 0 = ⟨B 0, hB 0⟩ ∧ ∀ n,
      Nonempty ((G n).1 ↪[L] (G (n + 1)).1) ∧ Nonempty (B (n + 1) ↪[L] (G (n + 1)).1) := by
    choose D hD using hnext
    exact ⟨fun n => Nat.rec ⟨B 0, hB 0⟩ (fun n C => D n C) n, rfl, fun n => hD n _⟩
  obtain ⟨M, j, hne, hcM, _, hf⟩ := frai_chain (fun n => (G n).1) (fun n => (hG n).1.some)
    (hK.nonempty _ (G 0).2)
    fun n => Structure.cg_iff_countable.1 (hK.fg _ (G n).2).cg
  refine ⟨M, hne, hcM, Set.Subset.antisymm ?_ fun A hA => ?_⟩
  · rintro A ⟨hA, hfg, ⟨g⟩⟩
    obtain ⟨n, h, _⟩ := hf A hfg g
    exact frai_mem_of_embedding hK hh hA hfg (G n).2 h
  · obtain ⟨n, ⟨e⟩⟩ := hBK A hA
    have h1 : Nonempty (B n ↪[L] (G n).1) := by
      cases n with
      | zero => rw [hG0]; exact ⟨Embedding.refl L _⟩
      | succ n => exact (hG n).2
    obtain ⟨g⟩ := h1
    exact ⟨hK.nonempty A hA, hK.fg A hA, ⟨(j n).comp (g.comp e.toEmbedding)⟩⟩

end Math3.F8
