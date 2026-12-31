/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.SetTheory.Cardinal.Regular
import Math3.F8.Ch07Types

/-!
# F8 Chapter 7: long elementary chains

This module has the tool for the constructions with elementary chains in Chapter 7 of the volume F8.

* `mtyp_tower` is transfinite recursion in a set with an order, with a step and with upper bounds.
* `mtyp_long_chain` makes an elementary chain along a well-order, such that each step has a given
  property. Its members are structures on subsets of one large set.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal

universe u v w w'

/-- Transfinite recursion with a step `St` and with upper bounds for the relation `R`. The
property `V i` is the size condition at the stage `i`. -/
theorem mtyp_tower {I : Type*} [LinearOrder I] [WellFoundedLT I] {X : Type*} (R : X → X → Prop)
    (hr : ∀ x, R x x) (ht : ∀ x y z, R x y → R y z → R x z) (V : I → X → Prop)
    (St : I → X → X → Prop) (x₀ : X)
    (hstep : ∀ i x, R x₀ x → V i x → ∃ y, R x y ∧ St i x y)
    (hub : ∀ (i : I) (G : Set.Iio i → X), (∀ j k, j ≤ k → R (G j) (G k)) → (∀ j, R x₀ (G j)) →
      (∀ j : Set.Iio i, ∃ x, V j x ∧ St j x (G j)) →
        ∃ U, R x₀ U ∧ V i U ∧ ∀ j, R (G j) U) :
    ∃ F E : I → X, (∀ i, R x₀ (F i) ∧ V i (F i) ∧ R (F i) (E i) ∧ St i (F i) (E i)) ∧
      ∀ i j, i < j → R (E i) (F j) := by
  classical
  let e : I → X → X := fun i x => if h : ∃ y, R x y ∧ St i x y then h.choose else x
  have he : ∀ i x, R x₀ x → V i x → R x (e i x) ∧ St i x (e i x) := fun i x h1 h2 => by
    have h3 := hstep i x h1 h2
    have h4 : e i x = h3.choose := dite_eq_left h3
    rw [h4]
    exact h3.choose_spec
  let T : ∀ i : I, (∀ j, j < i → X) → X := fun i rec =>
    if h : ∃ U, R x₀ U ∧ V i U ∧ ∀ j (hj : j < i), R (e j (rec j hj)) U then h.choose else x₀
  let F : I → X := (wellFounded_lt (α := I)).fix T
  have hF : ∀ i, F i = T i fun j _ => F j := fun i => WellFounded.fix_eq _ T i
  have key : ∀ i, R x₀ (F i) ∧ V i (F i) ∧ ∀ j, j < i → R (e j (F j)) (F i) := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have h1 : ∃ U, R x₀ U ∧ V i U ∧ ∀ j (_ : j < i), R (e j (F j)) U := by
        obtain ⟨U, h2, h3, h4⟩ := hub i (fun j => e j (F j))
          (fun j k hjk => by
            rcases hjk.eq_or_lt with rfl | hlt
            · exact hr _
            · exact ht _ _ _ ((ih k k.2).2.2 j hlt) (he k _ (ih k k.2).1 (ih k k.2).2.1).1)
          (fun j => ht _ _ _ (ih j j.2).1 (he j _ (ih j j.2).1 (ih j j.2).2.1).1)
          fun j => ⟨F j, (ih j j.2).2.1, (he j _ (ih j j.2).1 (ih j j.2).2.1).2⟩
        exact ⟨U, h2, h3, fun j hj => h4 ⟨j, hj⟩⟩
      have h5 : F i = h1.choose := (hF i).trans (dite_eq_left h1)
      rw [h5]
      exact h1.choose_spec
  exact ⟨F, fun i => e i (F i), fun i => ⟨(key i).1, (key i).2.1, he i _ (key i).1 (key i).2.1⟩,
    fun i j hij => (key j).2.2 i hij⟩

variable {L : Language.{u, v}}

/-- A structure that is not larger than a cardinal of another universe has a copy there. -/
theorem mtyp_shrink {N : Type w'} [L.Structure N] {κ : Cardinal.{w}}
    (h : Cardinal.lift.{w} #N ≤ Cardinal.lift.{w'} κ) :
    ∃ (K : Type w) (_ : L.Structure K), Nonempty (N ≃[L] K) ∧
      Cardinal.lift.{w'} #K = Cardinal.lift.{w} #N := by
  obtain ⟨a, ha⟩ := Cardinal.mem_range_lift_of_le h
  have h1 : Cardinal.lift.{w'} #a.out = Cardinal.lift.{w} #N := by rw [Cardinal.mk_out, ha]
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.1 h1.symm
  exact ⟨a.out, e.inducedStructure, ⟨e.inducedStructureEquiv⟩, h1⟩

/-! ### Structures on subsets of one set -/

/-- A structure on a nonempty subset of `Ω`. -/
structure MtypPiece (L : Language.{u, v}) (Ω : Type w) where
  /-- The set of the elements. -/
  carrier : Set Ω
  /-- The structure. -/
  str : L.Structure carrier
  /-- There is an element. -/
  nonempty : Nonempty carrier

attribute [instance] MtypPiece.str MtypPiece.nonempty

variable {Ω : Type w}

/-- One structure is an elementary substructure of the other. -/
def MtypPiece.Le (x y : MtypPiece L Ω) : Prop :=
  ∃ e : x.carrier ↪ₑ[L] y.carrier, ∀ a, (e a : Ω) = a

theorem MtypPiece.Le.refl (x : MtypPiece L Ω) : x.Le x :=
  ⟨ElementaryEmbedding.refl L _, fun _ => rfl⟩

theorem MtypPiece.Le.trans {x y z : MtypPiece L Ω} (h : x.Le y) (h' : y.Le z) : x.Le z := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨f.comp e, fun a => (hf _).trans (he a)⟩

theorem MtypPiece.Le.subset {x y : MtypPiece L Ω} (h : x.Le y) : x.carrier ⊆ y.carrier := by
  obtain ⟨e, he⟩ := h
  intro a ha
  have h1 := (e ⟨a, ha⟩).2
  rwa [he ⟨a, ha⟩] at h1

/-- A structure with an injective map to `Ω` has a copy on the range of the map. -/
theorem mtyp_piece_of {B : Type w'} [L.Structure B] [Nonempty B] (h : B → Ω)
    (hh : Function.Injective h) :
    ∃ (y : MtypPiece L Ω) (g : B ≃[L] y.carrier), ∀ b, (g b : Ω) = h b := by
  let E : B ≃ Set.range h := Equiv.ofInjective h hh
  exact ⟨⟨Set.range h, E.inducedStructure, ⟨E (Classical.arbitrary B)⟩⟩, E.inducedStructureEquiv,
    fun _ => rfl⟩

/-- An elementary extension that is not too large has a copy in `Ω`. -/
theorem mtyp_piece_copy [Infinite Ω] (x : MtypPiece L Ω) (hx : #x.carrier < #Ω) {B : Type w}
    [L.Structure B] (f : x.carrier ↪ₑ[L] B) (hB : #B < #Ω) :
    ∃ (y : MtypPiece L Ω) (e : x.carrier ↪ₑ[L] y.carrier) (g : B ≃[L] y.carrier),
      (∀ a, (e a : Ω) = a) ∧ ∀ a, g (f a) = e a := by
  classical
  have h1 : #((Set.range f)ᶜ : Set B) ≤ #((x.carrier)ᶜ : Set Ω) := by
    rw [Cardinal.mk_compl_of_infinite _ hx]
    exact (Cardinal.mk_set_le _).trans hB.le
  obtain ⟨k⟩ := h1
  let h : B → Ω := fun b => if hb : b ∈ Set.range f then (hb.choose : Ω) else k ⟨b, hb⟩
  have h2 : ∀ a, h (f a) = a := fun a => by
    have hb : f a ∈ Set.range f := ⟨a, rfl⟩
    have h3 : h (f a) = hb.choose := dite_eq_left hb
    rw [h3, f.injective hb.choose_spec]
  have h3 : ∀ b (hb : b ∉ Set.range f), h b = k ⟨b, hb⟩ := fun b hb => dite_eq_right hb
  have h4 : Function.Injective h := by
    intro b b' hbb
    by_cases hb : b ∈ Set.range f <;> by_cases hb' : b' ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hb
      obtain ⟨a', rfl⟩ := hb'
      rw [h2, h2] at hbb
      rw [Subtype.ext hbb]
    · obtain ⟨a, rfl⟩ := hb
      rw [h2, h3 b' hb'] at hbb
      exact ((k ⟨b', hb'⟩).2 (hbb ▸ a.2)).elim
    · obtain ⟨a, rfl⟩ := hb'
      rw [h2, h3 b hb] at hbb
      exact ((k ⟨b, hb⟩).2 (hbb ▸ a.2)).elim
    · rw [h3 b hb, h3 b' hb'] at hbb
      exact congrArg Subtype.val (k.injective (Subtype.ext hbb))
  have : Nonempty B := ⟨f (Classical.arbitrary x.carrier)⟩
  obtain ⟨y, g, hg⟩ := mtyp_piece_of (L := L) h h4
  exact ⟨y, g.toElementaryEmbedding.comp f, g, fun a => (hg _).trans (h2 a), fun _ => rfl⟩

/-- The union of an elementary chain of structures on subsets of `Ω`. -/
theorem mtyp_piece_union {J : Type*} [LinearOrder J] [Nonempty J] (G : J → MtypPiece L Ω)
    (hG : ∀ i j, i ≤ j → (G i).Le (G j)) :
    ∃ U : MtypPiece L Ω, U.carrier = ⋃ i, (G i).carrier ∧ ∀ i, (G i).Le U := by
  have hfin : ∀ {n : ℕ} (xs : Fin n → ↥(⋃ i, (G i).carrier)),
      ∃ i, ∀ k, (xs k : Ω) ∈ (G i).carrier := by
    intro n xs
    choose d hd using fun k => Set.mem_iUnion.1 (xs k).2
    obtain ⟨i, hi⟩ := (Set.finite_range d).bddAbove
    exact ⟨i, fun k => (hG _ _ (hi ⟨k, rfl⟩)).subset (hd k)⟩
  let idx : ∀ {n : ℕ} (_ : Fin n → ↥(⋃ i, (G i).carrier)), J := fun xs => (hfin xs).choose
  have hidx : ∀ {n : ℕ} (xs : Fin n → ↥(⋃ i, (G i).carrier)) (k), (xs k : Ω) ∈
      (G (idx xs)).carrier := fun xs => (hfin xs).choose_spec
  have hmono : ∀ i j, i ≤ j → ∀ {n : ℕ} (xs : Fin n → Ω) (hi : ∀ k, xs k ∈ (G i).carrier)
      (hj : ∀ k, xs k ∈ (G j).carrier),
      (∀ f : L.Functions n, ((funMap f fun k => ⟨xs k, hi k⟩ : (G i).carrier) : Ω) =
        (funMap f fun k => ⟨xs k, hj k⟩ : (G j).carrier)) ∧
      ∀ r : L.Relations n, RelMap r (fun k => (⟨xs k, hi k⟩ : (G i).carrier)) ↔
        RelMap r (fun k => (⟨xs k, hj k⟩ : (G j).carrier)) := by
    intro i j hij n xs hi hj
    obtain ⟨e, he⟩ := hG i j hij
    have h1 : e ∘ (fun k => (⟨xs k, hi k⟩ : (G i).carrier)) =
        fun k => (⟨xs k, hj k⟩ : (G j).carrier) := funext fun k => Subtype.ext (he _)
    refine ⟨fun f => ?_, fun r => ?_⟩
    · rw [← h1, ← e.map_fun, he]
    · rw [← h1, e.map_rel]
  have hcmp : ∀ i j, ∀ {n : ℕ} (xs : Fin n → Ω) (hi : ∀ k, xs k ∈ (G i).carrier)
      (hj : ∀ k, xs k ∈ (G j).carrier),
      (∀ f : L.Functions n, ((funMap f fun k => ⟨xs k, hi k⟩ : (G i).carrier) : Ω) =
        (funMap f fun k => ⟨xs k, hj k⟩ : (G j).carrier)) ∧
      ∀ r : L.Relations n, RelMap r (fun k => (⟨xs k, hi k⟩ : (G i).carrier)) ↔
        RelMap r (fun k => (⟨xs k, hj k⟩ : (G j).carrier)) := by
    intro i j n xs hi hj
    rcases le_total i j with h | h
    · exact hmono i j h xs hi hj
    · have h1 := hmono j i h xs hj hi
      exact ⟨fun f => (h1.1 f).symm, fun r => (h1.2 r).symm⟩
  let str : L.Structure ↥(⋃ i, (G i).carrier) :=
    { funMap := fun f xs =>
        ⟨(funMap f fun k => (⟨xs k, hidx xs k⟩ : (G (idx xs)).carrier) : (G (idx xs)).carrier),
          Set.mem_iUnion.2 ⟨_, Subtype.coe_prop _⟩⟩
      RelMap := fun r xs => RelMap r fun k => (⟨xs k, hidx xs k⟩ : (G (idx xs)).carrier) }
  have hne : Nonempty ↥(⋃ i, (G i).carrier) := by
    obtain ⟨a⟩ := (G (Classical.arbitrary J)).nonempty
    exact ⟨⟨a, Set.mem_iUnion.2 ⟨_, a.2⟩⟩⟩
  let inc : ∀ i, (G i).carrier ↪[L] ↥(⋃ i, (G i).carrier) := fun i =>
    { toFun := fun a => ⟨a, Set.mem_iUnion.2 ⟨i, a.2⟩⟩
      inj' := fun a b hab => by
        have h1 := congrArg (fun z : ↥(⋃ i, (G i).carrier) => (z : Ω)) hab
        exact Subtype.ext h1
      map_fun' := fun f x => Subtype.ext ((hcmp _ _ (fun k => (x k : Ω)) _ _).1 f)
      map_rel' := fun r x => (hcmp _ _ (fun k => (x k : Ω)) _ _).2 r }
  let S : J → L.Substructure ↥(⋃ i, (G i).carrier) := fun i => (inc i).toHom.range
  let eq : ∀ i, (G i).carrier ≃[L] S i := fun i => (inc i).equivRange
  have heq : ∀ i a, ((eq i a : S i) : ↥(⋃ i, (G i).carrier)) = inc i a := fun i a => rfl
  have hS : MstrIsElementaryChain S := by
    intro i j hij
    obtain ⟨e, he⟩ := hG i j hij.le
    refine ⟨(eq j).toElementaryEmbedding.comp (e.comp (eq i).symm.toElementaryEmbedding),
      fun x => ?_⟩
    obtain ⟨a, rfl⟩ := (eq i).surjective x
    have h1 : (eq i).symm (eq i a) = a := (eq i).symm_apply_apply a
    change ((eq j (e ((eq i).symm (eq i a))) : S j) : ↥(⋃ i, (G i).carrier)) = _
    rw [h1, heq, heq]
    exact Subtype.ext (he a)
  have hU : ∀ x : ↥(⋃ i, (G i).carrier), ∃ i, x ∈ S i := fun x => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 x.2
    exact ⟨i, ⟨⟨x, hi⟩, rfl⟩⟩
  have hel := (mstr_elementary_chain.{u, v, w, w} hS hU).1
  refine ⟨⟨⋃ i, (G i).carrier, str, hne⟩, rfl, fun i => ?_⟩
  let S' : L.ElementarySubstructure ↥(⋃ i, (G i).carrier) := ⟨S i, hel i⟩
  exact ⟨S'.subtype.comp (eq i).toElementaryEmbedding, fun a => rfl⟩

/-! ### The long chain -/

/-- An elementary chain along a well-order `I`. Each member is smaller than the regular cardinal
`θ`, and the elementary embedding of a member into a later member has the property `Q`, if each
small structure has a small elementary extension with this property. -/
theorem mtyp_long_chain {θ : Cardinal.{w}} (hθ : θ.IsRegular)
    (Q : ∀ (A B : Type w) [L.Structure A] [L.Structure B], (A ↪ₑ[L] B) → Prop)
    (hQ : ∀ (A B C : Type w) [L.Structure A] [L.Structure B] [L.Structure C] (f : A ↪ₑ[L] B)
      (g : B ↪ₑ[L] C), Q A B f → Q A C (g.comp f))
    (hstep : ∀ (A : Type w) [L.Structure A] [Nonempty A], #A < θ →
      ∃ (B : Type w) (_ : L.Structure B) (f : A ↪ₑ[L] B), #B < θ ∧ Q A B f)
    (M : Type w) [L.Structure M] [Nonempty M] (hM : #M < θ)
    (I : Type w) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I < θ) :
    ∃ (N : Type w) (_ : L.Structure N) (G : I → Type w) (_ : ∀ i, L.Structure (G i))
      (ι : ∀ i, G i ↪ₑ[L] N) (j : M ↪ₑ[L] N),
      #N < θ ∧ (∀ i, #(G i) < θ) ∧ (∀ i, Nonempty (G i)) ∧
      (∀ i a, ∃ b, ι i b = j a) ∧ (∀ x, ∃ i a, ι i a = x) ∧
      ∀ i k, i < k → ∃ f : G i ↪ₑ[L] G k, (∀ a, ι k (f a) = ι i a) ∧ Q (G i) (G k) f := by
  let Ω : Type w := θ.out
  have hΩ : #Ω = θ := Cardinal.mk_out θ
  have : Infinite Ω := Cardinal.infinite_iff.2 (hΩ ▸ hθ.aleph0_le)
  obtain ⟨h⟩ : #M ≤ #Ω := hΩ ▸ hM.le
  obtain ⟨x₀, j₀, -⟩ := mtyp_piece_of (L := L) h h.injective
  have hx₀ : #x₀.carrier < θ := (Cardinal.mk_congr j₀.toEquiv.symm).trans_lt hM
  have hun : ∀ {J : Type w} [LinearOrder J] [Nonempty J] (G : J → MtypPiece L Ω),
      #J < θ → (∀ i, #(G i).carrier < θ) → #(⋃ i, (G i).carrier : Set Ω) < θ := by
    intro J _ _ G hJ hG
    exact (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hθ hJ).2 hG
  obtain ⟨F, E', hF, hFE⟩ := mtyp_tower (I := I) (X := MtypPiece L Ω) MtypPiece.Le
    MtypPiece.Le.refl (fun _ _ _ => MtypPiece.Le.trans) (fun _ x => #x.carrier < θ)
    (fun _ x y => #y.carrier < θ ∧ ∃ e : x.carrier ↪ₑ[L] y.carrier, (∀ a, (e a : Ω) = a) ∧
      Q _ _ e) x₀
    (fun i x _ hx => by
      obtain ⟨B, iB, f, hB, hf⟩ := hstep x.carrier hx
      obtain ⟨y, e, g, he, hge⟩ := mtyp_piece_copy x (hΩ ▸ hx) f (hΩ ▸ hB)
      have h1 : e = g.toElementaryEmbedding.comp f := ElementaryEmbedding.ext fun a =>
        (hge a).symm
      exact ⟨y, ⟨e, he⟩, (Cardinal.mk_congr g.toEquiv.symm).trans_lt hB, e, he,
        h1 ▸ hQ _ _ _ f _ hf⟩)
    (fun i G hG hG₀ hV => by
      rcases isEmpty_or_nonempty (Set.Iio i) with hi | hi
      · exact ⟨x₀, MtypPiece.Le.refl _, hx₀, fun j => (hi.false j).elim⟩
      · obtain ⟨U, hU, hGU⟩ := mtyp_piece_union G hG
        refine ⟨U, (hG₀ (Classical.arbitrary _)).trans (hGU _), ?_, hGU⟩
        rw [hU]
        refine hun G ((Cardinal.mk_set_le _).trans_lt hI) fun j => ?_
        obtain ⟨x, -, h1, -⟩ := hV j
        exact h1)
  obtain ⟨U, hU, hFU⟩ := mtyp_piece_union F fun i j hij => by
    rcases hij.eq_or_lt with rfl | hlt
    · exact MtypPiece.Le.refl _
    · exact (hF i).2.2.1.trans (hFE i j hlt)
  choose ι hι using hFU
  obtain ⟨e₀, he₀⟩ := (hF (Classical.arbitrary I)).1.trans ⟨ι _, hι _⟩
  refine ⟨U.carrier, U.str, fun i => (F i).carrier, fun i => (F i).str, ι,
    e₀.comp j₀.toElementaryEmbedding, ?_, fun i => (hF i).2.1, fun i => (F i).nonempty,
    fun i a => ?_, fun x => ?_, fun i k hik => ?_⟩
  · have h1 := hun F hI fun i => (hF i).2.1
    rw [← hU] at h1
    exact h1
  · obtain ⟨e, he⟩ := (hF i).1
    refine ⟨e (j₀ a), Subtype.ext ?_⟩
    rw [hι, he]
    exact (he₀ _).symm
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.subset x.2)
    exact ⟨i, ⟨x, hi⟩, Subtype.ext (hι i _)⟩
  · obtain ⟨-, e, he, hQe⟩ := (hF i).2.2.2
    obtain ⟨e', he'⟩ := hFE i k hik
    refine ⟨e'.comp e, fun a => Subtype.ext ?_, hQ _ _ _ e e' hQe⟩
    rw [hι, hι]
    exact (he' _).trans (he a)

end Math3.F8
