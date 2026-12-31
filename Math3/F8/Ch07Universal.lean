/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch07Homogeneous

/-!
# F8 Chapter 7: saturated means homogeneous and universal

This module has two results of Section 7.6 of the volume F8.

* A model that is at least as large as its language is saturated if and only if it is homogeneous
  and universal, `mtyp_homogeneous_universal`.
* Countable homogeneous models with the same types are isomorphic, `mtyp_homogeneous_unique`.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Cardinal

universe u v w w' w₁ w₂

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N]

/-- **Saturated means homogeneous and universal.** "Let `𝔐` be an `𝓛`-structure with `|M| ≥ |𝓛|`.
Then `𝔐` is saturated if and only if it is homogeneous and universal."

In Lean: `mstrSize L` is the size of the language, which is infinite. The language and the structure
live in any universes, so the bound has lifts of cardinals. -/
@[book "thm:mtyp-homogeneous-universal"]
theorem mtyp_homogeneous_universal [Nonempty M]
    (hL : Cardinal.lift.{w} (mstrSize L) ≤ Cardinal.lift.{max u v} #M) :
    MtypIsSaturated L M ↔ MtypIsHomogeneous L M ∧ MtypIsUniversal L M := by
  have hinf : ℵ₀ ≤ #M := mstr_aleph0_le hL
  refine ⟨fun h => ⟨fun A f hf hA b => ?_, fun K _ hK hc => ?_⟩, ?_⟩
  · obtain ⟨-, g, hg, -, hg'⟩ := mtyp_extend_one h hf (Cardinal.lift_lt.2 hA) b
    exact ⟨g, hg, hg'⟩
  · have : Nonempty K := hK.nonempty_iff.2 inferInstance
    obtain ⟨g, -⟩ := (mtyp_extend_many hinf h
      (mstr_empty_partial hK fun a => (a.2 : False).elim) (Cardinal.lift_lt.2 (by
        rw [Cardinal.mk_eq_zero]
        exact Cardinal.aleph0_pos.trans_le hinf))).2 (Cardinal.lift_le.2 hc)
    exact ⟨g⟩
  rintro ⟨hhom, huni⟩ A hA p hp
  obtain ⟨K, iK, f, b, hb⟩ := (mtyp_realize (Subtype.val : A → M) p).out 1 3 |>.1 hp.1
  let κ : Cardinal.{max u v w} := Cardinal.lift.{max u v} #M
  have hκ : ℵ₀ ≤ κ := Cardinal.aleph0_le_lift.2 hinf
  let X : Set K := Set.range (fun a : A => f a) ∪ Set.range b
  have hX : #X ≤ κ := by
    refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hκ ?_ ?_)
    · exact (mtyp_range_le.{w, max u v} fun a : A => f a).trans (Cardinal.lift_le.2 hA.le)
    · exact (Cardinal.lt_aleph0_of_finite _).le.trans hκ
  have hL' : Cardinal.lift.{max u v w} (mstrSize L) ≤ Cardinal.lift.{max u v} κ := by
    have h8 := Cardinal.lift_le.{max u v}.2 hL
    simpa [κ] using h8
  have hMK : κ ≤ #K := by
    have h1 := Cardinal.lift_mk_le_lift_mk_of_injective f.injective
    calc κ = Cardinal.lift.{max u v w} #M :=
          (congrFun Cardinal.lift_umax.{w, max u v} #M).symm
      _ ≤ Cardinal.lift.{w} #K := h1
      _ = #K := Cardinal.lift_id'.{w, max u v w} #K
  obtain ⟨S, hXS, hS⟩ := mstr_downward X κ
    (Cardinal.add_le_of_le (Cardinal.aleph0_le_lift.2 hκ) (Cardinal.lift_le.2 hX) hL') hMK
  have hfS : ∀ a : A, f a ∈ S := fun a => hXS (Or.inl ⟨a, rfl⟩)
  have hbS : ∀ i, b i ∈ S := fun i => hXS (Or.inr ⟨i, rfl⟩)
  obtain ⟨K', iK', ⟨e⟩, hK'⟩ := mtyp_shrink (L := L) (N := S) (κ := #M) (by
    rw [hS]
    simp [κ])
  have hK'M : #K' ≤ #M := by
    rw [hS] at hK'
    have h1 : Cardinal.lift.{max u v w} #K' = Cardinal.lift.{max u v w} #M := by
      rw [hK']
      simp [κ]
    exact (Cardinal.lift_inj.1 h1).le
  obtain ⟨g⟩ := huni K' ((e.symm.toElementaryEmbedding.elementarilyEquivalent.trans
    S.subtype.elementarilyEquivalent).trans f.elementarilyEquivalent.symm) hK'M
  let c₀ : A ⊕ Fin 1 → S := Sum.elim (fun a => ⟨f a, hfS a⟩) fun i => ⟨b i, hbS i⟩
  have h1 : MtypSame L (S.subtype ∘ c₀) (g ∘ (e.toElementaryEmbedding ∘ c₀)) :=
    (mtyp_same_embedding S.subtype c₀).trans
      ((mtyp_same_embedding e.toElementaryEmbedding c₀).symm.trans
        (mtyp_same_embedding g _).symm)
  have h2 : S.subtype ∘ c₀ = Sum.elim (f ∘ Subtype.val) b := by
    funext s
    rcases s with s | s <;> rfl
  rw [h2] at h1
  let d : A ⊕ Fin 1 → M := g ∘ (e.toElementaryEmbedding ∘ c₀)
  have h3 : MtypSame L (d ∘ Sum.inl) (Subtype.val : A → M) :=
    (h1.comp Sum.inl).symm.trans (mtyp_same_embedding f _)
  obtain ⟨y, hy⟩ := hhom.pairs h3.pairs (by
    rw [← Set.range_comp]
    exact Cardinal.mk_range_le.trans_lt hA) (d (Sum.inr 0))
  refine ⟨fun _ => y, fun φ hφ => ?_⟩
  have h4 := (h1 φ).1 (hb φ hφ)
  have h5 := hy.formula φ (Sum.elim (fun a : A => (d (Sum.inl a), (a : M)))
    fun _ => (d (Sum.inr 0), y)) (by
      rintro (a | i)
      · exact Or.inr ⟨a, rfl⟩
      · exact Or.inl rfl)
  have h6 : (fun q => (Sum.elim (fun a : A => (d (Sum.inl a), (a : M)))
      (fun _ : Fin 1 => (d (Sum.inr 0), y)) q).1) = d := by
    funext s
    rcases s with s | s
    · rfl
    · exact congrArg (fun i => d (Sum.inr i)) (Subsingleton.elim 0 s)
  have h7 : (fun q => (Sum.elim (fun a : A => (d (Sum.inl a), (a : M)))
      (fun _ : Fin 1 => (d (Sum.inr 0), y)) q).2) = Sum.elim Subtype.val fun _ => y := by
    funext s
    rcases s with s | s <;> rfl
  rw [h6, h7] at h5
  exact h5.1 h4

/-! ### Countable homogeneous models -/

/-- In a countable homogeneous model a finite partial elementary map extends to one more element. -/
theorem MtypIsHomogeneous.finite_pairs (h : MtypIsHomogeneous L M) {S : Set (M × M)}
    (hS : UlprPairs L S) (hf : S.Finite) (x : M) : ∃ y, UlprPairs L (insert (x, y) S) := by
  by_cases hx : ∃ y, (x, y) ∈ S
  · obtain ⟨y, hy⟩ := hx
    exact ⟨y, by rwa [Set.insert_eq_of_mem hy]⟩
  refine MtypIsKHomogeneous.pairs h hS ?_ x
  have h1 : (Prod.fst '' S).Finite := hf.image _
  rcases finite_or_infinite M with hM | hM
  · have h2 : Prod.fst '' S ⊂ Set.univ := by
      refine (Set.ssubset_univ_iff).2 fun h3 => hx ?_
      obtain ⟨s, hs, rfl⟩ := h3.ge (Set.mem_univ x)
      exact ⟨s.2, hs⟩
    rw [← Cardinal.mk_univ (α := M), ← Set.cast_ncard h1, ← Set.cast_ncard Set.finite_univ]
    exact_mod_cast Set.ncard_lt_ncard h2
  · exact (Cardinal.lt_aleph0_iff_finite.2 h1.to_subtype).trans_le (Cardinal.aleph0_le_mk M)

/-- One step of the back and forth between countable homogeneous models with the same types. -/
theorem mtyp_homogeneous_forth (hN : MtypIsHomogeneous L N)
    (h : ∀ (n : ℕ) (a : Fin (n + 1) → M), ∃ b : Fin (n + 1) → N, MtypSame L a b)
    {S : Set (M × N)} (hS : UlprPairs L S) (hf : S.Finite) (x : M) :
    ∃ y, UlprPairs L (insert (x, y) S) := by
  have : Finite S := hf.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  let a : Fin n → M := fun i => (e.symm i).1.1
  let b : Fin n → N := fun i => (e.symm i).1.2
  have hab : MtypSame L a b := hS.same.comp e.symm
  obtain ⟨d, hd⟩ := h n (Fin.cons x a)
  have h1 : MtypSame L a (d ∘ Fin.succ) := hd.comp Fin.succ
  obtain ⟨y, hy⟩ := hN.finite_pairs (h1.symm.trans hab).pairs (Set.finite_range _) (d 0)
  have h2 : MtypSame L (d : Fin (n + 1) → N) (Fin.cons y b : Fin (n + 1) → N) := by
    intro φ
    have h3 := hy.formula φ (Fin.cons (d 0, y) fun i => (d (Fin.succ i), b i)) (by
      intro i
      induction i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨i, rfl⟩)
    have h4 : (fun q => ((Fin.cons (d 0, y) fun i => (d (Fin.succ i), b i) :
        Fin (n + 1) → N × N) q).1) = d := by
      funext i
      induction i using Fin.cases <;> rfl
    have h5 : (fun q => ((Fin.cons (d 0, y) fun i => (d (Fin.succ i), b i) :
        Fin (n + 1) → N × N) q).2) = Fin.cons y b := by
      funext i
      induction i using Fin.cases <;> rfl
    rwa [h4, h5] at h3
  refine ⟨y, (hd.trans h2).pairs.mono ?_⟩
  rintro s (rfl | hs)
  · exact ⟨0, rfl⟩
  · refine ⟨(e ⟨s, hs⟩).succ, ?_⟩
    have h3 : e.symm (e ⟨s, hs⟩) = ⟨s, hs⟩ := e.symm_apply_apply _
    exact Prod.ext (congrArg (fun z : S => z.1.1) h3) (congrArg (fun z : S => z.1.2) h3)

theorem mtyp_same_of_tp {Q : Type w₁} {a : Q → M} {b : Q → N}
    (h : mtypTp L (Empty.elim : Empty → M) a = mtypTp L (Empty.elim : Empty → N) b) :
    MtypSame L a b :=
  (mtyp_same_iff_tp.2 h).comp Sum.inr

/-- **Countable homogeneous models.** "Let `𝔐` and `𝔑` be countable homogeneous models. Assume that
for each `n ≥ 1` the types `tp(a)` of the tuples `a ∈ Mⁿ` are exactly the types `tp(b)` of the
tuples `b ∈ Nⁿ`. Then `𝔐 ≅ 𝔑`."

In Lean: countable includes finite, and `tp(a)` is a type over the empty family of parameters. -/
@[book "prop:mtyp-homogeneous-unique"]
theorem mtyp_homogeneous_unique [Nonempty M] [Nonempty N] [Countable M] [Countable N]
    (hM : MtypIsHomogeneous L M) (hN : MtypIsHomogeneous L N)
    (h : ∀ n : ℕ, 1 ≤ n → (Set.range fun a : Fin n → M => mtypTp L (Empty.elim : Empty → M) a) =
      Set.range fun b : Fin n → N => mtypTp L (Empty.elim : Empty → N) b) :
    Nonempty (M ≃[L] N) := by
  have h1 : ∀ (n : ℕ) (a : Fin (n + 1) → M), ∃ b : Fin (n + 1) → N, MtypSame L a b := by
    intro n a
    obtain ⟨b, hb⟩ := (h (n + 1) (Nat.le_add_left 1 n)).le ⟨a, rfl⟩
    exact ⟨b, mtyp_same_of_tp hb.symm⟩
  have h2 : ∀ (n : ℕ) (b : Fin (n + 1) → N), ∃ a : Fin (n + 1) → M, MtypSame L b a := by
    intro n b
    obtain ⟨a, ha⟩ := (h (n + 1) (Nat.le_add_left 1 n)).ge ⟨b, rfl⟩
    exact ⟨a, mtyp_same_of_tp ha.symm⟩
  obtain ⟨b, hb⟩ := h1 0 fun _ => Classical.arbitrary M
  have hfin : ∀ S : Set (M × N), #S < ℵ₀ → S.Finite := fun S hS =>
    Set.finite_coe_iff.1 (Cardinal.lt_aleph0_iff_finite.1 hS)
  obtain ⟨e, -⟩ := mtyp_pairs_iso (L := L) (S₀ := (∅ : Set (M × N))) le_rfl
    (Cardinal.lift_le_aleph0.2 (Cardinal.mk_le_aleph0 (α := M)))
    (Cardinal.lift_le_aleph0.2 (Cardinal.mk_le_aleph0 (α := N)))
    (ulpr_pairs_empty hb.pairs.equivalent) (Cardinal.lt_aleph0_of_finite _)
    (fun S hS hS' x => mtyp_homogeneous_forth hN h1 hS (hfin S hS') x) fun S hS hS' y => by
      obtain ⟨x, hx⟩ := mtyp_homogeneous_forth hM h2 hS.swap
        ((hfin S hS').preimage Prod.swap_injective.injOn) y
      exact ⟨x, hx.insert_swap⟩
  exact ⟨e⟩

end Math3.F8
