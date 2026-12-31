/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch07BigModel

/-!
# F8 Chapter 7: equal types

Two tuples have the same type over a set exactly when a partial elementary map moves one to the
other, and exactly when an automorphism of an elementary extension does. This module has the
proposition of Section 7.2 of the volume F8. The automorphism comes from the big model,
`MtypIsBig.same`.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Cardinal

universe u v w w₁

variable {L : Language.{u, v}}

/-- In a structure with the properties of a big model, an automorphism moves a small family to each
family with the same type. -/
theorem MtypIsBig.same {U : Type w} [L.Structure U] {κ : Cardinal.{w}} (h : MtypIsBig L U κ)
    {P : Type w₁} {a b : P → U} (hs : MtypSame L a b) (hc : #(Set.range a) ≤ κ) :
    ∃ σ : U ≃[L] U, ∀ i, σ (a i) = b i := by
  obtain ⟨g, hg, hg'⟩ := hs.pairs.exists_partial (Set.range a) (by
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, i, rfl⟩)
  obtain ⟨σ, hσ⟩ := h.automorphism _ g hg hc
  exact ⟨σ, fun i => (hσ ⟨a i, i, rfl⟩).trans
    ((hs.pairs.eq_iff (hg' ⟨a i, i, rfl⟩) ⟨i, rfl⟩).1 rfl)⟩

/-- **Equal types.** "Let `𝔐` be an `𝓛`-structure, `A ⊆ M`, and `a, b ∈ Mⁿ`. These are equivalent.
1. `tp(a/A) = tp(b/A)`. 2. There is a partial elementary map `f` from `𝔐` to `𝔐` with domain
`A ∪ {a₁, …, aₙ}`, with `f(c) = c` for `c ∈ A` and `f(aᵢ) = bᵢ` for each `i`. 3. There are an
elementary extension `𝔑` of `𝔐` and an automorphism `σ` of `𝔑` with `σ(c) = c` for `c ∈ A` and
`σ(a) = b`."

In Lean: the elementary extension is a structure `N` with an elementary embedding `j` of `M`. -/
@[book "prop:mtyp-same-type"]
theorem mtyp_same_type {M : Type w} [L.Structure M] [Nonempty M] (A : Set M) {n : ℕ}
    (a b : Fin n → M) :
    List.TFAE [mtypTp L (Subtype.val : A → M) a = mtypTp L (Subtype.val : A → M) b,
      ∃ f : ↥(A ∪ Set.range a) → M, MstrIsPartialElementary L (A ∪ Set.range a) f ∧
        (∀ c : A, f ⟨c, Or.inl c.2⟩ = c) ∧ ∀ i, f ⟨a i, Or.inr ⟨i, rfl⟩⟩ = b i,
      ∃ (N : Type (max u v w)) (_ : L.Structure N) (j : M ↪ₑ[L] N) (σ : N ≃[L] N),
        (∀ c ∈ A, σ (j c) = j c) ∧ ∀ i, σ (j (a i)) = j (b i)] := by
  tfae_have 1 → 2 := fun h => by
    have h1 := (mtyp_same_iff_tp.2 h).pairs
    obtain ⟨g, hg, hg'⟩ := h1.exists_partial (A ∪ Set.range a) (by
      rintro _ (hc | ⟨i, rfl⟩)
      · exact ⟨_, Sum.inl ⟨_, hc⟩, rfl⟩
      · exact ⟨_, Sum.inr i, rfl⟩)
    exact ⟨g, hg, fun c => (h1.eq_iff (hg' _) ⟨Sum.inl c, rfl⟩).1 rfl,
      fun i => (h1.eq_iff (hg' _) ⟨Sum.inr i, rfl⟩).1 rfl⟩
  tfae_have 2 → 3 := by
    rintro ⟨f, hf, hfA, hfa⟩
    have h1 : MtypSame L (fun x : ↥(A ∪ Set.range a) => (x : M)) f := fun φ =>
      mstr_partial_formula hf φ id
    obtain ⟨N, iN, j, hN⟩ := mtyp_big_exists.{u, v, w, 0} (L := L) (M := M)
      (κ := Cardinal.lift.{max u v} #M + Cardinal.lift.{w} (mstrSize L)) (self_le_add_left _ _)
    have h2 : MtypSame L (j ∘ fun x : ↥(A ∪ Set.range a) => (x : M)) (j ∘ f) :=
      (mtyp_same_embedding j _).trans (h1.trans (mtyp_same_embedding j f).symm)
    obtain ⟨σ, hσ⟩ := hN.same h2 ((Cardinal.mk_le_mk_of_subset
      (Set.range_comp_subset_range _ _)).trans
      ((mtyp_range_le.{w, max u v} j).trans (self_le_add_right _ _)))
    refine ⟨N, iN, j, σ, fun c hc => ?_, fun i => ?_⟩
    · exact (hσ ⟨c, Or.inl hc⟩).trans (congrArg j (hfA ⟨c, hc⟩))
    · exact (hσ ⟨a i, Or.inr ⟨i, rfl⟩⟩).trans (congrArg j (hfa i))
  tfae_have 3 → 1 := by
    rintro ⟨N, iN, j, σ, hA, ha⟩
    refine mtyp_same_iff_tp.1 ?_
    have h1 : σ.toElementaryEmbedding ∘ (j ∘ Sum.elim (Subtype.val : A → M) a) =
        j ∘ Sum.elim (Subtype.val : A → M) b := by
      funext x
      rcases x with c | i
      · exact hA c c.2
      · exact ha i
    have h2 := (mtyp_same_embedding σ.toElementaryEmbedding
      (j ∘ Sum.elim (Subtype.val : A → M) a)).symm
    rw [h1] at h2
    exact (mtyp_same_embedding j _).symm.trans (h2.trans (mtyp_same_embedding j _))
  tfae_finish

end Math3.F8
