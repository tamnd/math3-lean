/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch07Saturated
import Math3.F8.Ch07Tower
import Math3.F8.Ch03Isomorphic

/-!
# F8 Chapter 7: homogeneous and universal models

This module has Section 7.6 of the volume F8.

* A partial elementary map into a saturated model extends to one more element, `mtyp_extend_one`,
  and to a set that is not too large, `mtyp_extend_many`.
* A partial elementary map of a homogeneous model extends to an automorphism,
  `mtyp_homogeneous_automorphism`.
* A model is saturated if and only if it is homogeneous and universal,
  `mtyp_homogeneous_universal`.
* Saturated models of one size are isomorphic, `mtyp_saturated_unique`, and so are countable
  homogeneous models with the same types, `mtyp_homogeneous_unique`.

The proofs use sets of pairs, `UlprPairs L S`, in the place of partial elementary maps, as in
Chapter 3. The transfinite back and forth is `mtyp_pairs_tower`.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Cardinal

universe u v w w' w₁ w₂

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N]

/-! ### Sets of pairs and partial elementary maps -/

/-- The pairs of two families with the same type form a partial elementary map. -/
theorem MtypSame.pairs {P : Type w₁} {a : P → M} {b : P → N} (h : MtypSame L a b) :
    UlprPairs L (Set.range fun i => (a i, b i)) := by
  intro φ
  choose s hs using fun x : Set.range fun i => (a i, b i) => x.2
  have h1 := h.comp s φ
  have h2 : a ∘ s = fun x : Set.range fun i => (a i, b i) => x.1.1 :=
    funext fun x => congrArg Prod.fst (hs x)
  have h3 : b ∘ s = fun x : Set.range fun i => (a i, b i) => x.1.2 :=
    funext fun x => congrArg Prod.snd (hs x)
  rwa [h2, h3] at h1

theorem UlprPairs.same {S : Set (M × N)} (h : UlprPairs L S) :
    MtypSame L (fun s : S => s.1.1) fun s : S => s.1.2 :=
  h

theorem UlprPairs.equivalent {S : Set (M × N)} (h : UlprPairs L S) : M ≅[L] N := by
  rw [elementarilyEquivalent_iff]
  intro φ
  have h1 := h.formula φ (Empty.elim : Empty → M × N) fun q => q.elim
  rwa [Subsingleton.elim (fun q : Empty => (Empty.elim q : M × N).1) default,
    Subsingleton.elim (fun q : Empty => (Empty.elim q : M × N).2) default] at h1

theorem UlprPairs.eq_iff {S : Set (M × N)} (h : UlprPairs L S) {x x' : M} {y y' : N}
    (h1 : (x, y) ∈ S) (h2 : (x', y') ∈ S) : x = x' ↔ y = y' := by
  have h3 := h.formula ((Term.var 0 : L.Term (Fin 2)).equal (Term.var 1)) ![(x, y), (x', y')]
    fun q => by fin_cases q <;> assumption
  rw [Formula.realize_equal, Formula.realize_equal] at h3
  exact h3

theorem UlprPairs.insert_swap {S : Set (M × N)} {x : M} {y : N}
    (h : UlprPairs L (insert (y, x) (Prod.swap ⁻¹' S))) : UlprPairs L (insert (x, y) S) := by
  refine h.swap.mono fun s hs => ?_
  rcases hs with rfl | hs
  · exact Or.inl rfl
  · exact Or.inr hs

/-- The set of the pairs of a partial elementary map. -/
theorem mtyp_pairs_of_partial {A : Set M} {f : A → N} (h : MstrIsPartialElementary L A f) :
    UlprPairs L (Set.range fun a : A => ((a : M), f a)) :=
  MtypSame.pairs fun φ => mstr_partial_formula h φ id

/-- A set of pairs gives a partial elementary map on each set of first members. -/
theorem UlprPairs.exists_partial {S : Set (M × N)} (h : UlprPairs L S) (B : Set M)
    (hB : ∀ b ∈ B, ∃ y, (b, y) ∈ S) :
    ∃ g : B → N, MstrIsPartialElementary L B g ∧ ∀ b : B, ((b : M), g b) ∈ S := by
  choose g hg using fun b : B => hB b b.2
  exact ⟨g, fun n φ a => h.formula φ (fun i => ((a i : M), g (a i))) fun i => hg _, hg⟩

/-- A set of pairs with all elements as first members gives an elementary embedding. -/
theorem UlprPairs.exists_embedding {S : Set (M × N)} (h : UlprPairs L S)
    (hB : ∀ b, ∃ y, (b, y) ∈ S) : ∃ g : M ↪ₑ[L] N, ∀ b, (b, g b) ∈ S := by
  choose g hg using hB
  exact ⟨⟨g, fun n φ a => (h.formula φ (fun i => (a i, g (a i))) fun i => hg _).symm⟩, hg⟩

theorem mtyp_equiv_of_bijective (g : M ↪ₑ[L] N) (h : Function.Bijective g) :
    ∃ e : M ≃[L] N, ∀ x, e x = g x :=
  ⟨{ _root_.Equiv.ofBijective g h with
      map_fun' := fun F x => g.map_fun F x
      map_rel' := fun R x => g.map_rel R x }, fun _ => rfl⟩

/-! ### One more element -/

/-- A partial elementary map into a saturated model extends to one more element, in terms of sets
of pairs. -/
theorem MtypIsKSaturated.pairs [Nonempty M] [Nonempty N] {κ : Cardinal.{w'}}
    (hN : MtypIsKSaturated L N κ) {S : Set (M × N)} (h : UlprPairs L S)
    (hS : #(Prod.snd '' S) < κ) (x : M) : ∃ y, UlprPairs L (insert (x, y) S) := by
  classical
  obtain ⟨y, hy⟩ := hN.same_one h.same (by
    have h1 : (Set.range fun s : S => s.1.2) = Prod.snd '' S := by
      rw [Set.image_eq_range]
    rwa [h1]) fun _ => x
  refine ⟨y 0, hy.pairs.mono ?_⟩
  rintro s (rfl | hs)
  · exact ⟨Sum.inr 0, rfl⟩
  · exact ⟨Sum.inl ⟨s, hs⟩, rfl⟩

/-- **One more element.** "Let `𝔑` be `κ`-saturated, and `f : A → N` a partial elementary map from
`𝔐` to `𝔑` with `|A| < κ`. Then for each `b ∈ M` there is a `c ∈ N` such that `f ∪ {(b, c)}` is
partial elementary."

In Lean: the map `f ∪ {(b, c)}` is `g`, with the domain `insert b A`, and `c` is its value at `b`.
The structures live in any universes, so the bound has lifts of cardinals. -/
@[book "lem:mtyp-extend-one"]
theorem mtyp_extend_one [Nonempty N] {κ : Cardinal.{w'}} (hN : MtypIsKSaturated L N κ) {A : Set M}
    {f : A → N} (hf : MstrIsPartialElementary L A f)
    (hA : Cardinal.lift.{w'} #A < Cardinal.lift.{w} κ) (b : M) :
    ∃ (c : N) (g : ↥(insert b A) → N), MstrIsPartialElementary L (insert b A) g ∧
      g ⟨b, Set.mem_insert _ _⟩ = c ∧
      ∀ a : A, g ⟨a, Set.mem_insert_of_mem _ a.2⟩ = f a := by
  have : Nonempty M := ⟨b⟩
  have h1 := mtyp_pairs_of_partial hf
  obtain ⟨y, hy⟩ := hN.pairs h1 (by
    have h2 : Prod.snd '' (Set.range fun a : A => ((a : M), f a)) = Set.range f := by
      rw [← Set.range_comp]
      rfl
    rw [h2]
    exact Cardinal.lift_lt.1 (Cardinal.mk_range_le_lift.trans_lt hA)) b
  obtain ⟨g, hg, hg'⟩ := hy.exists_partial (insert b A) (by
    rintro a (rfl | ha)
    · exact ⟨y, Or.inl rfl⟩
    · exact ⟨f ⟨a, ha⟩, Or.inr ⟨⟨a, ha⟩, rfl⟩⟩)
  exact ⟨_, g, hg, rfl, fun a => (hy.eq_iff (hg' _) (Or.inr ⟨a, rfl⟩)).1 rfl⟩

/-! ### The transfinite construction -/

/-- A list of the elements of a set that is not larger than the index set. -/
theorem mtyp_enum {X : Type w₁} [Nonempty X] (B : Set X) {I : Type w₂}
    (h : Cardinal.lift.{w₂} #B ≤ Cardinal.lift.{w₁} #I) : ∃ m : I → X, B ⊆ Set.range m := by
  obtain ⟨k⟩ := Cardinal.lift_mk_le'.1 h
  refine ⟨Function.extend k Subtype.val fun _ => Classical.arbitrary X, fun b hb => ⟨k ⟨b, hb⟩, ?_⟩⟩
  exact k.injective.extend_apply _ _ _

/-- The extension of a set of pairs in a transfinite number of steps. Each step gives a property
`D i` that larger sets keep. -/
theorem mtyp_pairs_tower {κ : Cardinal.{max w w'}} (hκ : ℵ₀ ≤ κ) {I : Type (max w w')}
    [LinearOrder I] [WellFoundedLT I] (hI : ∀ i : I, #(Set.Iio i) < κ) {S₀ : Set (M × N)}
    (hS₀ : UlprPairs L S₀) (hc : #S₀ < κ) (D : I → Set (M × N) → Prop)
    (hD : ∀ i S T, S ⊆ T → D i S → D i T)
    (step : ∀ i S, UlprPairs L S → #S < κ → ∃ T, S ⊆ T ∧ UlprPairs L T ∧ #T < κ ∧
      #T ≤ #S + ℵ₀ ∧ D i T) :
    ∃ U, S₀ ⊆ U ∧ UlprPairs L U ∧ ∀ i, D i U := by
  obtain ⟨F, E, hF, hFE⟩ := mtyp_tower (I := I) (X := Set (M × N)) (· ⊆ ·) (fun _ => subset_rfl)
    (fun _ _ _ => Set.Subset.trans)
    (fun i S => UlprPairs L S ∧ #S < κ ∧ #S ≤ #S₀ + #(Set.Iio i) + ℵ₀)
    (fun i S T => UlprPairs L T ∧ #T < κ ∧ #T ≤ #S + ℵ₀ ∧ D i T) S₀
    (fun i S _ hS => by
      obtain ⟨T, h1, h2⟩ := step i S hS.1 hS.2.1
      exact ⟨T, h1, h2⟩)
    (fun i G hG hG₀ hV => by
      rcases isEmpty_or_nonempty (Set.Iio i) with hi | hi
      · exact ⟨S₀, subset_rfl, ⟨hS₀, hc, (self_le_add_right _ _).trans (self_le_add_right _ _)⟩,
          fun j => (hi.false j).elim⟩
      · have h1 : ∀ j, UlprPairs L (G j) := fun j => (hV j).choose_spec.2.1
        have h2 : ∀ j, #(G j) < κ := fun j => (hV j).choose_spec.2.2.1
        have h3 : ∀ j, #(G j) ≤ #S₀ + #(Set.Iio i) + ℵ₀ := fun j => by
          obtain ⟨S, hS, -, -, h4, -⟩ := hV j
          refine h4.trans ((add_le_add_left hS.2.2 _).trans ?_)
          rw [add_assoc, Cardinal.aleph0_add_aleph0]
          have h5 : #(Set.Iio (j : I)) ≤ #(Set.Iio i) :=
            Cardinal.mk_le_mk_of_subset (Set.Iio_subset_Iio (le_of_lt j.2))
          gcongr
        have h6 : #(⋃ j, G j : Set (M × N)) ≤ #S₀ + #(Set.Iio i) + ℵ₀ := by
          refine (Cardinal.mk_iUnion_le G).trans ?_
          refine (mul_le_mul' (?_ : _ ≤ #S₀ + #(Set.Iio i) + ℵ₀) (ciSup_le' h3)).trans
            (Cardinal.mul_eq_self (self_le_add_left _ _)).le
          exact (self_le_add_left _ _).trans (self_le_add_right _ _)
        refine ⟨⋃ j, G j, (hG₀ (Classical.arbitrary _)).trans (Set.subset_iUnion G _),
          ⟨ulpr_pairs_iUnion hS₀.equivalent (fun j k => hG j k) h1, ?_, h6⟩,
          Set.subset_iUnion G⟩
        rcases hκ.eq_or_lt with rfl | hκ'
        · have : Finite (Set.Iio i) := Cardinal.lt_aleph0_iff_finite.1 (hI i)
          have h7 : ∀ j, (G j).Finite := fun j =>
            Set.finite_coe_iff.1 (Cardinal.lt_aleph0_iff_finite.1 (h2 j))
          exact Cardinal.lt_aleph0_iff_finite.2 (Set.finite_iUnion h7).to_subtype
        · exact h6.trans_lt (Cardinal.add_lt_of_lt hκ (Cardinal.add_lt_of_lt hκ hc (hI i)) hκ'))
  rcases isEmpty_or_nonempty I with hi | hi
  · exact ⟨S₀, subset_rfl, hS₀, fun i => (hi.false i).elim⟩
  have hmono : Monotone E := fun i j hij => by
    rcases hij.eq_or_lt with rfl | hlt
    · exact subset_rfl
    · exact (hFE i j hlt).trans (hF j).2.2.1
  have hS₀E : ∀ i, S₀ ⊆ E i := fun i => (hF i).1.trans (hF i).2.2.1
  exact ⟨⋃ i, E i, (hS₀E (Classical.arbitrary I)).trans (Set.subset_iUnion E _),
    ulpr_pairs_iUnion hS₀.equivalent hmono fun i => (hF i).2.2.2.1,
    fun i => hD i _ _ (Set.subset_iUnion E i) (hF i).2.2.2.2.2.2⟩

theorem mtyp_initial (κ : Cardinal.{w}) (i : κ.ord.ToType) : #(Set.Iio i) < κ := by
  have h1 : #(Set.Iio i) < #κ.ord.ToType := Cardinal.mk_Iio_lt i (by
    rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
  rwa [Cardinal.mk_ord_toType] at h1

/-- Back and forth of the length `κ` between two structures with at most `κ` elements. -/
theorem mtyp_pairs_iso [Nonempty M] [Nonempty N] {κ : Cardinal.{max w w'}} (hκ : ℵ₀ ≤ κ)
    (hM : Cardinal.lift.{w'} #M ≤ κ) (hN : Cardinal.lift.{w} #N ≤ κ) {S₀ : Set (M × N)}
    (hS₀ : UlprPairs L S₀) (hc : #S₀ < κ)
    (forth : ∀ S : Set (M × N), UlprPairs L S → #S < κ → ∀ x, ∃ y, UlprPairs L (insert (x, y) S))
    (back : ∀ S : Set (M × N), UlprPairs L S → #S < κ → ∀ y, ∃ x,
      UlprPairs L (insert (x, y) S)) :
    ∃ e : M ≃[L] N, ∀ s ∈ S₀, e s.1 = s.2 := by
  let I : Type (max w w') := κ.ord.ToType
  have hI : #I = κ := Cardinal.mk_ord_toType κ
  obtain ⟨m, hm⟩ := mtyp_enum (Set.univ : Set M) (I := I) (by
    rwa [Cardinal.mk_univ, hI, Cardinal.lift_umax.{w, w'}, Cardinal.lift_id'.{w, w'}])
  obtain ⟨n, hn⟩ := mtyp_enum (Set.univ : Set N) (I := I) (by
    rwa [Cardinal.mk_univ, hI, Cardinal.lift_umax.{w', w}, Cardinal.lift_id'.{w', w}])
  have hins : ∀ (S : Set (M × N)) s, #S < κ → #(insert s S : Set (M × N)) < κ := fun S s hS =>
    Cardinal.mk_insert_le.trans_lt (Cardinal.add_lt_of_lt hκ hS (one_lt_aleph0.trans_le hκ))
  obtain ⟨U, hU, hU', hD⟩ := mtyp_pairs_tower hκ (mtyp_initial κ) hS₀ hc
    (fun i S => (∃ y, (m i, y) ∈ S) ∧ ∃ x, (x, n i) ∈ S)
    (fun i S T hST h => ⟨h.1.imp fun _ h1 => hST h1, h.2.imp fun _ h1 => hST h1⟩)
    fun i S hS hS' => by
      obtain ⟨y, hy⟩ := forth S hS hS' (m i)
      obtain ⟨x, hx⟩ := back _ hy (hins _ _ hS') (n i)
      refine ⟨_, (Set.subset_insert _ _).trans (Set.subset_insert _ _), hx,
        hins _ _ (hins _ _ hS'), ?_, ⟨y, Or.inr (Or.inl rfl)⟩, x, Or.inl rfl⟩
      refine Cardinal.mk_insert_le.trans ((add_le_add_left Cardinal.mk_insert_le _).trans ?_)
      rw [add_assoc]
      gcongr
      exact (Cardinal.add_lt_of_lt le_rfl one_lt_aleph0 one_lt_aleph0).le
  obtain ⟨g, hg⟩ := hU'.exists_embedding fun x => by
    obtain ⟨i, rfl⟩ := hm (Set.mem_univ x)
    exact (hD i).1
  obtain ⟨e, he⟩ := mtyp_equiv_of_bijective g ⟨g.injective, fun y => by
    obtain ⟨i, rfl⟩ := hn (Set.mem_univ y)
    obtain ⟨x, hx⟩ := (hD i).2
    exact ⟨x, (hU'.eq_iff (hg x) hx).1 rfl⟩⟩
  exact ⟨e, fun s hs => (he _).trans ((hU'.eq_iff (hg _) (hU hs)).1 rfl)⟩

/-- **A whole set.** "Let `𝔑` be `κ`-saturated, `f : A → N` a partial elementary map from `𝔐` to `𝔑`
with `|A| < κ`, and `A ⊆ B ⊆ M` with `|B| ≤ κ`. Then `f` extends to a partial elementary map
`g : B → N`. If `|M| ≤ κ`, then `f` extends to an elementary embedding of `𝔐` into `𝔑`."

In Lean: the structures live in any universes, so the bounds have lifts of cardinals. -/
@[book "lem:mtyp-extend-many"]
theorem mtyp_extend_many [Nonempty M] [Nonempty N] {κ : Cardinal.{w'}} (hκ : ℵ₀ ≤ κ)
    (hN : MtypIsKSaturated L N κ) {A : Set M} {f : A → N} (hf : MstrIsPartialElementary L A f)
    (hA : Cardinal.lift.{w'} #A < Cardinal.lift.{w} κ) :
    (∀ B : Set M, (hAB : A ⊆ B) → Cardinal.lift.{w'} #B ≤ Cardinal.lift.{w} κ →
      ∃ g : B → N, MstrIsPartialElementary L B g ∧ ∀ a : A, g ⟨a, hAB a.2⟩ = f a) ∧
    (Cardinal.lift.{w'} #M ≤ Cardinal.lift.{w} κ → ∃ g : M ↪ₑ[L] N, ∀ a : A, g a = f a) := by
  have key : ∀ B : Set M, Cardinal.lift.{w'} #B ≤ Cardinal.lift.{w} κ →
      ∃ U : Set (M × N), (Set.range fun a : A => ((a : M), f a)) ⊆ U ∧ UlprPairs L U ∧
        ∀ b ∈ B, ∃ y, (b, y) ∈ U := by
    intro B hB
    have hκ' : ℵ₀ ≤ Cardinal.lift.{w} κ := Cardinal.aleph0_le_lift.2 hκ
    let I : Type (max w w') := (Cardinal.lift.{w} κ).ord.ToType
    have hI : #I = Cardinal.lift.{w} κ := Cardinal.mk_ord_toType _
    obtain ⟨m, hm⟩ := mtyp_enum B (I := I) (by
      rwa [hI, Cardinal.lift_umax.{w, w'}, Cardinal.lift_id'.{w, w'}])
    obtain ⟨U, hU, hU', hD⟩ := mtyp_pairs_tower hκ' (mtyp_initial _) (mtyp_pairs_of_partial hf)
      (by
        have h1 := Cardinal.mk_range_le_lift (f := fun a : A => ((a : M), f a))
        rw [Cardinal.lift_id', Cardinal.lift_umax.{w, w'}] at h1
        exact h1.trans_lt hA)
      (fun i S => ∃ y, (m i, y) ∈ S) (fun i S T hST h => h.imp fun _ h1 => hST h1)
      fun i S hS hS' => by
        obtain ⟨y, hy⟩ := hN.pairs hS (by
          have h1 := (Cardinal.mk_image_le_lift (f := (Prod.snd : M × N → N)) (s := S)).trans_lt
            (Cardinal.lift_lt.2 hS')
          simpa using h1) (m i)
        exact ⟨_, Set.subset_insert _ _, hy, Cardinal.mk_insert_le.trans_lt
          (Cardinal.add_lt_of_lt hκ' hS' (one_lt_aleph0.trans_le hκ')),
          Cardinal.mk_insert_le.trans (add_le_add_right one_lt_aleph0.le _), y, Or.inl rfl⟩
    refine ⟨U, hU, hU', fun b hb => ?_⟩
    obtain ⟨i, rfl⟩ := hm hb
    exact hD i
  refine ⟨fun B hAB hB => ?_, fun hM => ?_⟩
  · obtain ⟨U, hU, hU', hd⟩ := key B hB
    obtain ⟨g, hg, hg'⟩ := hU'.exists_partial B hd
    exact ⟨g, hg, fun a => (hU'.eq_iff (hg' _) (hU ⟨a, rfl⟩)).1 rfl⟩
  · obtain ⟨U, hU, hU', hd⟩ := key Set.univ (by rwa [Cardinal.mk_univ])
    obtain ⟨g, hg⟩ := hU'.exists_embedding fun b => hd b trivial
    exact ⟨g, fun a => (hU'.eq_iff (hg _) (hU ⟨a, rfl⟩)).1 rfl⟩

/-! ### Homogeneous and universal models -/

/-- **Homogeneous and universal models.** "Let `𝔐` be an `𝓛`-structure and `κ` an infinite cardinal.
1. `𝔐` is *`κ`-homogeneous* if for each partial elementary map `f : A → M` from `𝔐` to `𝔐` with
`|A| < κ` and each `b ∈ M` there is a `c ∈ M` such that `f ∪ {(b, c)}` is partial elementary."

In Lean: the map `f ∪ {(b, c)}` is `g`, with the domain `insert b A`, and `c` is `g(b)`.

Partial: This declaration is the first sentence of part 1. The homogeneous models are
`MtypIsHomogeneous`, and part 2, the universal models, is `MtypIsUniversal`. -/
@[book "def:mtyp-homogeneous"]
def MtypIsKHomogeneous (L : Language.{u, v}) (M : Type w) [L.Structure M] (κ : Cardinal.{w}) :
    Prop :=
  ∀ (A : Set M) (f : A → M), MstrIsPartialElementary L A f → #A < κ → ∀ b : M,
    ∃ g : ↥(insert b A) → M, MstrIsPartialElementary L (insert b A) g ∧
      ∀ a : A, g ⟨a, Set.mem_insert_of_mem _ a.2⟩ = f a

/-- **Homogeneous and universal models.** "It is a **homogeneous model** if this holds for each such
`f` with `|A| < |M|`."

Partial: This declaration is the last sentence of part 1. The `κ`-homogeneous models are
`MtypIsKHomogeneous`, and part 2, the universal models, is `MtypIsUniversal`. -/
@[book "def:mtyp-homogeneous"]
def MtypIsHomogeneous (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  MtypIsKHomogeneous L M #M

/-- **Homogeneous and universal models.** "2. `𝔐` is a **universal model** if each `𝓛`-structure
`𝔑 ≡ 𝔐` with `|N| ≤ |M|` has an elementary embedding into `𝔐`."

In Lean: the structure `N` lives in the universe of `M`. A structure of any other universe with at
most `|M|` elements has a copy there, `mtyp_shrink`.

Partial: This declaration is part 2. Part 1 is `MtypIsKHomogeneous` and `MtypIsHomogeneous`. -/
@[book "def:mtyp-homogeneous"]
def MtypIsUniversal (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (N : Type w) [L.Structure N], (N ≅[L] M) → #N ≤ #M → Nonempty (N ↪ₑ[L] M)

theorem MtypIsKHomogeneous.pairs {κ : Cardinal.{w}} (h : MtypIsKHomogeneous L M κ)
    {S : Set (M × M)} (hS : UlprPairs L S) (hc : #(Prod.fst '' S) < κ) (x : M) :
    ∃ y, UlprPairs L (insert (x, y) S) := by
  obtain ⟨f, hf, hf'⟩ := hS.exists_partial (Prod.fst '' S) (by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s.2, hs⟩)
  obtain ⟨g, hg, hg'⟩ := h _ f hf hc x
  refine ⟨g ⟨x, Set.mem_insert _ _⟩, (mtyp_pairs_of_partial hg).mono ?_⟩
  rintro s (rfl | hs)
  · exact ⟨⟨x, Set.mem_insert _ _⟩, rfl⟩
  · refine ⟨⟨s.1, Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩⟩, Prod.ext rfl ?_⟩
    exact (hg' ⟨s.1, ⟨s, hs, rfl⟩⟩).trans ((hS.eq_iff (hf' _) hs).1 rfl)

/-- **Automorphisms of a homogeneous model.** "Let `𝔐` be an infinite homogeneous model and
`f : A → M` a partial elementary map from `𝔐` to `𝔐` with `|A| < |M|`. Then `f` extends to an
automorphism of `𝔐`." -/
@[book "prop:mtyp-homogeneous-automorphism"]
theorem mtyp_homogeneous_automorphism [Infinite M] (h : MtypIsHomogeneous L M) {A : Set M}
    {f : A → M} (hf : MstrIsPartialElementary L A f) (hA : #A < #M) :
    ∃ σ : M ≃[L] M, ∀ a : A, σ a = f a := by
  have h1 : ∀ S : Set (M × M), UlprPairs L S → #S < #M → ∀ x, ∃ y,
      UlprPairs L (insert (x, y) S) := fun S hS hc x =>
    MtypIsKHomogeneous.pairs h hS (Cardinal.mk_image_le.trans_lt hc) x
  obtain ⟨e, he⟩ := mtyp_pairs_iso (Cardinal.aleph0_le_mk M) (Cardinal.lift_id _).le
    (Cardinal.lift_id _).le (mtyp_pairs_of_partial hf) (Cardinal.mk_range_le.trans_lt hA) h1
    fun S hS hc y => by
      obtain ⟨x, hx⟩ := h1 (Prod.swap ⁻¹' S) hS.swap (by
        rw [← Set.image_swap_eq_preimage_swap]
        exact Cardinal.mk_image_le.trans_lt hc) y
      exact ⟨x, hx.insert_swap⟩
  exact ⟨e, fun a => he _ ⟨a, rfl⟩⟩

/-- **Uniqueness of saturated models.** "Let `𝔐` and `𝔑` be infinite saturated models with `𝔐 ≡ 𝔑`
and `|M| = |N|`. Then `𝔐 ≅ 𝔑`. Moreover each partial elementary map `f : A → N` from `𝔐` to `𝔑` with
`|A| < |M|` extends to an isomorphism."

In Lean: the structures live in any universes, so `|M| = |N|` has lifts of cardinals. -/
@[book "thm:mtyp-saturated-unique"]
theorem mtyp_saturated_unique [Infinite M] [Infinite N] (hM : MtypIsSaturated L M)
    (hN : MtypIsSaturated L N) (h : M ≅[L] N)
    (hc : Cardinal.lift.{w'} #M = Cardinal.lift.{w} #N) :
    Nonempty (M ≃[L] N) ∧ ∀ (A : Set M) (f : A → N), MstrIsPartialElementary L A f → #A < #M →
      ∃ e : M ≃[L] N, ∀ a : A, e a = f a := by
  have h2 : ∀ (A : Set M) (f : A → N), MstrIsPartialElementary L A f → #A < #M →
      ∃ e : M ≃[L] N, ∀ a : A, e a = f a := by
    intro A f hf hA
    obtain ⟨e, he⟩ := mtyp_pairs_iso (κ := Cardinal.lift.{w'} #M)
      (Cardinal.aleph0_le_lift.2 (Cardinal.aleph0_le_mk M)) le_rfl hc.ge
      (mtyp_pairs_of_partial hf) (by
        have h1 := Cardinal.mk_range_le_lift (f := fun a : A => ((a : M), f a))
        rw [Cardinal.lift_id', Cardinal.lift_umax.{w, w'}] at h1
        exact h1.trans_lt (Cardinal.lift_lt.2 hA))
      (fun S hS hS' x => hN.pairs hS (by
        have h1 := (Cardinal.mk_image_le_lift (f := (Prod.snd : M × N → N)) (s := S)).trans_lt
          (Cardinal.lift_lt.2 (hS'.trans_eq hc))
        simpa using h1) x)
      fun S hS hS' y => by
        obtain ⟨x, hx⟩ := hM.pairs hS.swap (by
          have h1 := (Cardinal.mk_image_le_lift (f := (Prod.fst : M × N → M)) (s := S)).trans_lt
            (Cardinal.lift_lt.2 hS')
          have h2 : Prod.snd '' (Prod.swap ⁻¹' S : Set (N × M)) = Prod.fst '' S := by
            rw [← Set.image_swap_eq_preimage_swap, Set.image_image]
            rfl
          rw [h2]
          simpa using h1) y
        exact ⟨x, hx.insert_swap⟩
    exact ⟨e, fun a => he _ ⟨a, rfl⟩⟩
  refine ⟨?_, h2⟩
  obtain ⟨e, -⟩ := h2 ∅ (fun a => (a.2 : False).elim) (mstr_empty_partial h _) (by
    rw [Cardinal.mk_eq_zero]
    exact Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk M))
  exact ⟨e⟩

end Math3.F8
