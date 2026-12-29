/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.ModelTheory.Satisfiability
import Math3.F8.Ch03Ultraproducts

/-!
# F8 Chapter 3: which classes have axioms

This module ties Section 3.5 of the volume F8. A class of structures is the class of the models of
a set of sentences exactly when it is closed under ultraproducts and under elementary equivalence,
and it is the class of the models of one sentence exactly when this holds for the class and for its
complement.

A class of `L`-structures is a set of nonempty `L`-structures of one universe. The type of these
structures is `UlprStr L`, which is Mathlib's type of the nonempty models of the empty theory.
The universe is large enough to contain a finite set of `L`-sentences, so that the index sets of
the proofs belong to it.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Math3.F2

universe u v w w' w₁

/-! ### Finite conjunctions, and ultraproducts that are equivalent to a structure -/

section Equivalent

variable {L : Language.{u, v}}

/-- The conjunction of a finite set of sentences. -/
noncomputable def ulprConj (Δ : Finset L.Sentence) : L.Sentence :=
  Formula.iInf fun σ : Δ => (σ : L.Sentence)

/-- The conjunction is true exactly when all the sentences are true. -/
theorem ulpr_realize_conj (Δ : Finset L.Sentence) (M : Type w) [L.Structure M] :
    M ⊨ ulprConj Δ ↔ ∀ σ ∈ Δ, M ⊨ σ :=
  Formula.realize_iInf.trans ⟨fun h σ hσ => h ⟨σ, hσ⟩, fun h σ => h σ σ.2⟩

/-- The negation of a sentence is true exactly when the sentence is false. -/
theorem ulpr_realize_not (σ : L.Sentence) (M : Type w) [L.Structure M] :
    M ⊨ σ.not ↔ ¬M ⊨ σ :=
  Iff.rfl

variable (L) in
/-- The type of the nonempty `L`-structures of a universe. -/
abbrev UlprStr : Type (max u v (w + 1)) :=
  Theory.ModelType.{u, v, w} (∅ : L.Theory)

/-- The step that the theorems on classes and on pseudofinite structures share. Let `P` be a
property of structures. If for each finite set `Δ` of sentences that are true in `M` there is a
structure with `P` in which the sentences of `Δ` are true, then `M` is elementarily equivalent to
an ultraproduct of structures with `P`. The index set is the set of the finite sets of sentences
that are true in `M`. -/
theorem ulpr_equivalent_ultraproduct.{x, y, z, z', z₁} {L : Language.{x, y}}
    (M : Type z) [L.Structure M] (P : UlprStr.{x, y, z'} L → Prop)
    (h : ∀ Δ : Finset L.Sentence, (∀ σ ∈ Δ, M ⊨ σ) → ∃ N, P N ∧ ∀ σ ∈ Δ, N ⊨ σ) :
    ∃ (I : Type (max x y z₁)) (U : Ultrafilter I) (N : I → UlprStr.{x, y, z'} L),
      (∀ i, P (N i)) ∧ ((LskUltraproduct U fun i => N i) ≅[L] M) := by
  classical
  let J : Type (max x y z₁) := ULift.{z₁} {Δ : Finset L.Sentence // ∀ σ ∈ Δ, M ⊨ σ}
  let X : L.Sentence → Set J := fun σ => {j | σ ∈ j.down.1}
  obtain ⟨U, hU⟩ := lsk_fip {s : Set J | ∃ σ : L.Sentence, M ⊨ σ ∧ X σ = s} fun t ht hfin => by
    choose g hg hgs using fun s : t => ht s.2
    have hfin' : Finite t := hfin.to_subtype
    let _ : Fintype t := Fintype.ofFinite t
    refine ⟨ULift.up ⟨Finset.univ.image g, fun σ hσ => ?_⟩, fun s hs => ?_⟩
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hσ
      exact hg s
    · have h1 := hgs ⟨s, hs⟩
      have h2 : ULift.up ⟨Finset.univ.image g, fun σ hσ => by
          obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hσ
          exact hg s⟩ ∈ X (g ⟨s, hs⟩) :=
        Finset.mem_image_of_mem g (Finset.mem_univ _)
      rw [h1] at h2
      exact h2
  choose N hP hN using fun j : J => h j.down.1 j.down.2
  have key : ∀ σ : L.Sentence, M ⊨ σ → (LskUltraproduct U fun j => N j) ⊨ σ := fun σ hσ =>
    (Ultraproduct.sentence_realize σ).2
      (Filter.mem_of_superset (hU (X σ) ⟨σ, hσ, rfl⟩) fun j hj => hN j σ hj)
  refine ⟨J, U, N, hP, elementarilyEquivalent_iff.2 fun σ => ⟨fun h1 => ?_, key σ⟩⟩
  by_contra h2
  exact key σ.not h2 h1

end Equivalent

/-! ### Classes -/

section Classes

variable {L : Language.{u, v}}

/-- A class of structures is axiomatizable when it is the class of all models of a set of
sentences. -/
def UlprIsAxiomatizable (C : Set (UlprStr.{u, v, w} L)) : Prop :=
  ∃ T : L.Theory, ∀ M : UlprStr.{u, v, w} L, M ∈ C ↔ M ⊨ T

/-- A class of structures is closed under ultraproducts when each ultraproduct of members of the
class is in the class, for all index sets and all ultrafilters. -/
def UlprClosedUltraproducts (C : Set (UlprStr.{u, v, w} L)) : Prop :=
  ∀ (I : Type w) (U : Ultrafilter I) (M : I → UlprStr.{u, v, w} L), (∀ i, M i ∈ C) →
    Theory.ModelType.of (∅ : L.Theory) (LskUltraproduct U fun i => M i) ∈ C

/-- A class of structures is closed under elementary equivalence when it contains, with a
structure `M`, each structure that is elementarily equivalent to `M`. -/
def UlprClosedEquivalence (C : Set (UlprStr.{u, v, w} L)) : Prop :=
  ∀ M N : UlprStr.{u, v, w} L, M ∈ C → (N ≅[L] M) → N ∈ C

/-- **Theorem (Classes that have axioms).** A class `C` of `L`-structures is axiomatizable if and
only if it is closed under ultraproducts and under elementary equivalence.

In Lean: `C` is a set of nonempty structures of the universe `max u v w`, where the symbols of `L`
belong to the universes `u` and `v` and `w` is any universe, and the index sets belong to the same
universe. An ultrafilter exists only on a nonempty index set. -/
@[book "thm:ulpr-elementary-class"]
theorem ulpr_elementary_class (C : Set (UlprStr.{u, v, max u v w} L)) :
    UlprIsAxiomatizable C ↔ UlprClosedUltraproducts C ∧ UlprClosedEquivalence C := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨fun I U M hM => (hT _).2 ?_, fun M N hM h => (hT N).2 ?_⟩
    · exact ulpr_model (Filter.Eventually.of_forall fun i => (hT (M i)).1 (hM i))
    · exact h.theory_model_iff.2 ((hT M).1 hM)
  · rintro ⟨hU, hE⟩
    refine ⟨{σ | ∀ N ∈ C, N ⊨ σ}, fun M => ⟨fun hM => (Theory.model_iff _).2 fun σ hσ => hσ M hM,
      fun hM => ?_⟩⟩
    obtain ⟨I, U, N, hN, heq⟩ :=
      ulpr_equivalent_ultraproduct.{u, v, max u v w, max u v w, w} M (fun N => N ∈ C)
        fun Δ hΔ => by
          by_contra hcon
          push Not at hcon
          have h1 : (ulprConj Δ).not ∈ {σ : L.Sentence | ∀ N ∈ C, N ⊨ σ} := fun N hN hreal => by
            obtain ⟨σ, hσ, hσN⟩ := hcon N hN
            exact hσN ((ulpr_realize_conj Δ N).1 hreal σ hσ)
          exact (Theory.model_iff _).1 hM _ h1 ((ulpr_realize_conj Δ M).2 hΔ)
    exact hE (Theory.ModelType.of ∅ (LskUltraproduct U fun i => N i)) M (hU I U N hN) heq.symm

/-- **Corollary (Finitely many axioms).** Let `C` be a class of `L`-structures, and let `C'` be
the class of the `L`-structures that are not in `C`. Then `C` is the class of the models of one
sentence if and only if both `C` and `C'` are closed under ultraproducts and under elementary
equivalence. -/
@[book "cor:ulpr-finite-axioms"]
theorem ulpr_finite_axioms (C : Set (UlprStr.{u, v, max u v w} L)) :
    (∃ σ : L.Sentence, ∀ M : UlprStr.{u, v, max u v w} L, M ∈ C ↔ M ⊨ σ) ↔
      (UlprClosedUltraproducts C ∧ UlprClosedEquivalence C) ∧
        UlprClosedUltraproducts Cᶜ ∧ UlprClosedEquivalence Cᶜ := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨(ulpr_elementary_class.{u, v, w} C).1 ⟨{σ}, fun M => ?_⟩,
      (ulpr_elementary_class.{u, v, w} Cᶜ).1 ⟨{σ.not}, fun M => ?_⟩⟩
    · rw [hσ M, Theory.model_iff]
      exact ⟨fun h τ hτ => by rwa [Set.mem_singleton_iff.1 hτ], fun h => h σ rfl⟩
    · rw [Set.mem_compl_iff, hσ M, Theory.model_iff]
      refine ⟨fun h τ hτ => ?_, fun h => h σ.not rfl⟩
      rw [Set.mem_singleton_iff.1 hτ]
      exact h
  · rintro ⟨h1, h2⟩
    obtain ⟨T, hT⟩ := (ulpr_elementary_class.{u, v, w} C).2 h1
    obtain ⟨T', hT'⟩ := (ulpr_elementary_class.{u, v, w} Cᶜ).2 h2
    have hunsat : ¬(T ∪ T').IsSatisfiable := fun ⟨M⟩ => by
      let N : Theory.ModelType.{u, v, max u v w} (T ∪ T') :=
        Theory.ModelType.ulift.{u, v, max u v, w} M
      let K : UlprStr.{u, v, max u v w} L := Theory.ModelType.of ∅ N
      have hK : N ⊨ T ∪ T' := N.is_model
      have h3 : K ∈ C := (hT K).2 (hK.mono Set.subset_union_left)
      have h4 : K ∈ Cᶜ := (hT' K).2 (hK.mono Set.subset_union_right)
      exact h4 h3
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable] at hunsat
    have hex : ∃ T₀ : Finset L.Sentence, (T₀ : L.Theory) ⊆ T ∪ T' ∧
        ¬Theory.IsSatisfiable (T₀ : L.Theory) := by
      by_contra hcon
      push Not at hcon
      exact hunsat hcon
    obtain ⟨T₀, hsub, hT₀⟩ := hex
    refine ⟨ulprConj (T₀.filter (· ∈ T)), fun M => ?_⟩
    rw [ulpr_realize_conj]
    constructor
    · intro hM σ hσ
      exact (Theory.model_iff T).1 ((hT M).1 hM) σ (Finset.mem_filter.1 hσ).2
    · intro hM
      by_contra hMC
      have hM' : M ⊨ T' := (hT' M).1 hMC
      have hM₀ : M ⊨ (T₀ : L.Theory) := (Theory.model_iff _).2 fun σ hσ => by
        rcases hsub hσ with h3 | h3
        · exact hM σ (Finset.mem_filter.2 ⟨Finset.mem_coe.1 hσ, h3⟩)
        · exact (Theory.model_iff T').1 hM' σ h3
      exact hT₀ (Theory.Model.isSatisfiable M)

end Classes

end Math3.F8
