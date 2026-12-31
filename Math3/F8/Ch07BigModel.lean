/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch07Homogeneous
import Math3.F8.Ch07Existence

/-!
# F8 Chapter 7: the big model

This module has the big model of Section 7.7 of the volume F8.

* `MtypIsBig` is the three properties of a big model for a cardinal `κ`, and `MtypIsBigModel` is the
  big model of a theory.
* Each structure has an elementary extension with these properties, `mtyp_big_model`.

The book makes a chain of the length `κ⁺` whose members have a growing size. Here the chain lives in
a larger universe, where its members are the small structures, and the union has a copy in the
universe of the start. Each step realizes all types of the step before, and extends each partial
elementary map of the step before to an elementary embedding.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Cardinal

universe u v w w' w₁ w₂

variable {L : Language.{u, v}}

/-! ### One step -/

section Step

variable {A : Type w} [L.Structure A] {B : Type w'} [L.Structure B]

/-- The elementary extension `f` extends each partial elementary map of the small structure to an
elementary embedding. -/
def MtypExtendsAll (f : A ↪ₑ[L] B) : Prop :=
  ∀ S : Set (A × A), UlprPairs L S → ∃ h : A ↪ₑ[L] B, ∀ s ∈ S, h s.1 = f s.2

theorem MtypExtendsAll.comp {C : Type w₁} [L.Structure C] {f : A ↪ₑ[L] B} (h : MtypExtendsAll f)
    (g : B ↪ₑ[L] C) : MtypExtendsAll (g.comp f) := fun S hS => by
  obtain ⟨k, hk⟩ := h S hS
  exact ⟨g.comp k, fun s hs => congrArg g (hk s hs)⟩

/-- The two properties of a step do not change with isomorphic copies of the two structures. -/
theorem MtypExtendsAll.equiv {A' : Type w₁} [L.Structure A'] {B' : Type w₂} [L.Structure B']
    {f : A ↪ₑ[L] B} (h : MtypExtendsAll f) (e : A' ≃[L] A) (e' : B ≃[L] B') :
    MtypExtendsAll ((e'.toElementaryEmbedding.comp f).comp e.toElementaryEmbedding) := by
  intro S hS
  have h1 : MtypSame L (fun s : S => e.toElementaryEmbedding s.1.1)
      fun s : S => e.toElementaryEmbedding s.1.2 :=
    (mtyp_same_embedding e.toElementaryEmbedding _).trans
      (hS.same.trans (mtyp_same_embedding e.toElementaryEmbedding _).symm)
  obtain ⟨k, hk⟩ := h _ h1.pairs
  exact ⟨(e'.toElementaryEmbedding.comp k).comp e.toElementaryEmbedding, fun s hs =>
    congrArg e' (hk _ ⟨⟨s, hs⟩, rfl⟩)⟩

theorem MtypRealizesAll.equiv {A' : Type w₁} [L.Structure A'] {B' : Type w₂} [L.Structure B']
    [Nonempty A] {f : A ↪ₑ[L] B} (h : ∀ κ, MtypRealizesAll κ f) (e : A' ≃[L] A) (e' : B ≃[L] B')
    (κ : Cardinal.{w₁}) :
    MtypRealizesAll κ ((e'.toElementaryEmbedding.comp f).comp e.toElementaryEmbedding) := by
  intro X _ p hp
  have : Nonempty A' := ⟨e.symm (Classical.arbitrary A)⟩
  have h1 : MtypIsPartial (e.toElementaryEmbedding ∘ (Subtype.val : X → A')) p :=
    (mtyp_partial_congr (mtyp_same_embedding e.toElementaryEmbedding _) p).2 hp.1
  exact ((h _).family _ le_rfl h1).map e'.toElementaryEmbedding

end Step

/-- Each structure has an elementary extension that extends all its partial elementary maps and
realizes all types over its subsets. -/
theorem mtyp_big_step {A : Type (max u v w)} [L.Structure A] [Nonempty A] :
    ∃ (B : Type (max u v w)) (_ : L.Structure B) (f : A ↪ₑ[L] B),
      MtypExtendsAll f ∧ ∀ κ, MtypRealizesAll κ f := by
  let ι₁ : Type (max u v w) := {S : Set (A × A) // UlprPairs L S}
  obtain ⟨B₁, iB₁, f₁, hf₁⟩ := mtyp_realize_family.{u, v, max u v w, max u v w, max u v w,
    max u v w} (M := A) (ι := ι₁) (P := fun S => S.1) (β := fun _ => A)
    (fun S s => s.1.2) (fun S => mtypTp L (fun s : S.1 => s.1.1) (id : A → A))
    fun S => ((mtyp_complete_congr S.2.same _).1 (mtyp_tp_complete _ _)).1
  have : Nonempty B₁ := ⟨f₁ (Classical.arbitrary A)⟩
  let ι₂ : Type (max u v w) := Σ X : Set A,
    {p : Set (L.Formula (X ⊕ Fin 1)) // MtypIsComplete (Subtype.val : X → A) p}
  obtain ⟨B, iB, f₂, hf₂⟩ := mtyp_realize_family.{u, v, max u v w, max u v w, max u v w, 0}
    (M := B₁) (ι := ι₂) (P := fun i => i.1) (β := fun _ => Fin 1)
    (fun i => f₁ ∘ (Subtype.val : i.1 → A)) (fun i => i.2.1)
    fun i => ((mtyp_complete_congr (mtyp_same_embedding f₁ _) _).2 i.2.2).1
  refine ⟨B, iB, f₂.comp f₁, MtypExtendsAll.comp (fun S hS => ?_) f₂, fun κ X _ p hp =>
    hf₂ ⟨X, p, hp⟩⟩
  obtain ⟨b, hb⟩ := hf₁ ⟨S, hS⟩
  have h1 : MtypSame L (Sum.elim (fun s : S => s.1.1) (id : A → A))
      (Sum.elim (f₁ ∘ fun s : S => s.1.2) b) := by
    intro φ
    refine ⟨fun h => hb φ h, fun h => ?_⟩
    by_contra hn
    exact Formula.realize_not.1 (hb φ.not (Formula.realize_not.2 hn)) h
  refine ⟨⟨b, fun n φ x => ((h1.comp (Sum.inr ∘ x)) φ).symm⟩, fun s hs => ?_⟩
  exact (h1.pairs.eq_iff (x := s.1) (x' := s.1) ⟨Sum.inr s.1, rfl⟩ ⟨Sum.inl ⟨s, hs⟩, rfl⟩).1 rfl

/-! ### Automorphisms of the union of a chain -/

section Chain

variable {κ : Cardinal.{w}} {N : Type w} [L.Structure N]
  {G : (Order.succ κ).ord.ToType → Type w} [∀ i, L.Structure (G i)]

/-- A set with at most `κ` pairs that is a partial elementary map extends to an automorphism of the
union of a chain of the length `κ⁺`, when each step extends the partial elementary maps of the
member before. -/
theorem mtyp_chain_automorphism (hκ : ℵ₀ ≤ κ) (ι : ∀ i, G i ↪ₑ[L] N)
    (hcov : ∀ x, ∃ i a, ι i a = x)
    (hQ : ∀ i k, i < k → ∃ f : G i ↪ₑ[L] G k, (∀ a, ι k (f a) = ι i a) ∧ MtypExtendsAll f)
    {S₀ : Set (N × N)} (hS₀ : UlprPairs L S₀) (hc : #S₀ ≤ κ) :
    ∃ σ : N ≃[L] N, ∀ s ∈ S₀, σ s.1 = s.2 := by
  have hmono : ∀ i k, i ≤ k → Set.range (ι i) ⊆ Set.range (ι k) := fun i k hik => by
    rcases hik.eq_or_lt with rfl | hlt
    · exact subset_rfl
    obtain ⟨f, hf, -⟩ := hQ i k hlt
    rintro _ ⟨a, rfl⟩
    exact ⟨f a, hf a⟩
  let Bnd : (Order.succ κ).ord.ToType → Set (N × N) → Prop := fun i S =>
    ∀ s ∈ S, s.1 ∈ Set.range (ι i) ∧ s.2 ∈ Set.range (ι i)
  have hBnd : ∀ i k S, i ≤ k → Bnd i S → Bnd k S := fun i k S hik h s hs =>
    ⟨hmono i k hik (h s hs).1, hmono i k hik (h s hs).2⟩
  have half : ∀ i S, UlprPairs L S → Bnd i S → ∃ k, i < k ∧ ∃ T, S ⊆ T ∧ UlprPairs L T ∧
      Bnd k T ∧ ∀ a, ∃ y, (ι i a, y) ∈ T := by
    intro i S hS hi
    obtain ⟨k, hk⟩ := mtyp_bounded hκ (J := Unit) (by simpa using one_lt_aleph0.le.trans hκ)
      fun _ => i
    obtain ⟨f, hf, hf'⟩ := hQ i k (hk ())
    have h1 : UlprPairs L {q : G i × G i | (ι i q.1, ι i q.2) ∈ S} := fun φ => by
      have h2 := hS.formula φ (fun q : {q : G i × G i | (ι i q.1, ι i q.2) ∈ S} =>
        (ι i q.1.1, ι i q.1.2)) fun q => q.2
      exact ((ι i).map_formula φ _).symm.trans (h2.trans ((ι i).map_formula φ _))
    obtain ⟨g, hg⟩ := hf' _ h1
    refine ⟨k, hk (), Set.range fun a => (ι i a, ι k (g a)), ?_, ?_, ?_, fun a => ⟨_, a, rfl⟩⟩
    · rintro ⟨x, y⟩ hs
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := hi _ hs
      exact ⟨a, Prod.ext rfl ((congrArg (ι k) (hg (a, b) hs)).trans (hf b))⟩
    · exact MtypSame.pairs ((mtyp_same_embedding (ι i) id).trans
        ((mtyp_same_embedding ((ι k).comp g) id).symm))
    · rintro _ ⟨a, rfl⟩
      exact ⟨hmono i k (hk ()).le ⟨a, rfl⟩, ⟨g a, rfl⟩⟩
  have hbd₀ : ∃ i, Bnd i S₀ := by
    obtain ⟨i, c, hc⟩ := mtyp_chain_lift hκ ι hcov (fun i k hik => hmono i k hik.le)
      (Sum.elim (fun s : S₀ => s.1.1) fun s : S₀ => s.1.2) (Cardinal.lift_le.2
        (Cardinal.mk_range_le.trans (by
          rw [Cardinal.mk_sum, Cardinal.lift_id]
          exact Cardinal.add_le_of_le hκ hc hc)))
    exact ⟨i, fun s hs => ⟨⟨_, hc (Sum.inl ⟨s, hs⟩)⟩, ⟨_, hc (Sum.inr ⟨s, hs⟩)⟩⟩⟩
  obtain ⟨F, E, hF, hFE⟩ := mtyp_tower (I := (Order.succ κ).ord.ToType) (X := Set (N × N))
    (· ⊆ ·) (fun _ => subset_rfl) (fun _ _ _ => Set.Subset.trans)
    (fun _ S => UlprPairs L S ∧ ∃ j, Bnd j S)
    (fun i _ T => UlprPairs L T ∧ (∃ j, Bnd j T) ∧ (∀ a, ∃ y, (ι i a, y) ∈ T) ∧
      ∀ a, ∃ x, (x, ι i a) ∈ T) S₀
    (fun i S _ hS => by
      obtain ⟨hS, j, hj⟩ := hS
      obtain ⟨m, hm⟩ := mtyp_bounded hκ (J := Bool)
        (by simpa using (Cardinal.ofNat_lt_aleph0 (n := 2)).le.trans hκ) (Bool.rec i j)
      obtain ⟨k, hk, T₁, h1, h2, h3, h4⟩ := half m S hS (hBnd j m S (hm true).le hj)
      obtain ⟨l, -, T₂, h5, h6, h7, h8⟩ := half k (Prod.swap ⁻¹' T₁) h2.swap
        fun s hs => (h3 _ hs).symm
      have h9 : T₁ ⊆ Prod.swap ⁻¹' T₂ := fun s hs => h5 (by exact hs)
      refine ⟨Prod.swap ⁻¹' T₂, h1.trans h9, h6.swap, ⟨l, fun s hs => (h7 _ hs).symm⟩,
        fun a => ?_, fun a => ?_⟩
      · obtain ⟨b, hb⟩ := hmono i m (hm false).le ⟨a, rfl⟩
        obtain ⟨y, hy⟩ := h4 b
        exact ⟨y, h9 (hb ▸ hy)⟩
      · obtain ⟨b, hb⟩ := hmono i k ((hm false).trans hk).le ⟨a, rfl⟩
        obtain ⟨y, hy⟩ := h8 b
        exact ⟨y, by
          change (ι i a, y) ∈ T₂
          exact hb ▸ hy⟩)
    (fun i H hH hH₀ hV => by
      rcases isEmpty_or_nonempty (Set.Iio i) with hi | hi
      · exact ⟨S₀, subset_rfl, ⟨hS₀, hbd₀⟩, fun j => (hi.false j).elim⟩
      choose x _ h1 using hV
      choose b hb using fun j => (h1 j).2.1
      obtain ⟨m, hm⟩ := mtyp_bounded hκ (Cardinal.lift_le.2 (by
        have h2 : #(Set.Iio i) < #(Order.succ κ).ord.ToType := Cardinal.mk_Iio_lt i (by
          rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
        rw [Cardinal.mk_ord_toType] at h2
        exact Order.lt_succ_iff.1 h2)) b
      refine ⟨⋃ j, H j, (hH₀ (Classical.arbitrary _)).trans (Set.subset_iUnion H _),
        ⟨ulpr_pairs_iUnion hS₀.equivalent (fun j k => hH j k) fun j => (h1 j).1, m, ?_⟩,
        Set.subset_iUnion H⟩
      intro s hs
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hs
      exact hBnd _ _ _ (hm j).le (hb j) s hj)
  have hmonoE : Monotone E := fun i j hij => by
    rcases hij.eq_or_lt with rfl | hlt
    · exact subset_rfl
    · exact (hFE i j hlt).trans (hF j).2.2.1
  have hU : UlprPairs L (⋃ i, E i) :=
    ulpr_pairs_iUnion hS₀.equivalent hmonoE fun i => (hF i).2.2.2.1
  obtain ⟨g, hg⟩ := hU.exists_embedding fun x => by
    obtain ⟨i, a, rfl⟩ := hcov x
    obtain ⟨y, hy⟩ := (hF i).2.2.2.2.2.1 a
    exact ⟨y, Set.mem_iUnion.2 ⟨i, hy⟩⟩
  obtain ⟨σ, hσ⟩ := mtyp_equiv_of_bijective g ⟨g.injective, fun y => by
    obtain ⟨i, a, rfl⟩ := hcov y
    obtain ⟨x, hx⟩ := (hF i).2.2.2.2.2.2 a
    exact ⟨x, (hU.eq_iff (hg x) (Set.mem_iUnion.2 ⟨i, hx⟩)).1 rfl⟩⟩
  refine ⟨σ, fun s hs => (hσ _).trans ((hU.eq_iff (hg _) ?_).1 rfl)⟩
  obtain ⟨i, -⟩ := hcov s.1
  exact Set.mem_iUnion.2 ⟨i, (hF i).2.2.1 ((hF i).1 hs)⟩

end Chain

/-! ### The big model -/

theorem MtypIsKSaturated.equiv {M : Type w} [L.Structure M] [Nonempty M] {N : Type w'}
    [L.Structure N] {κ : Cardinal.{w}} {κ' : Cardinal.{w'}} (h : MtypIsKSaturated L M κ)
    (e : M ≃[L] N) (hκ : Cardinal.lift.{w} κ' ≤ Cardinal.lift.{w'} κ) :
    MtypIsKSaturated L N κ' := by
  intro A hA p hp
  have : Nonempty N := ⟨e (Classical.arbitrary M)⟩
  have h1 := (h.family (e.symm.toElementaryEmbedding ∘ (Subtype.val : A → N))
    (Cardinal.lift_lt.1 (Cardinal.mk_range_le_lift.trans_lt
      ((Cardinal.lift_lt.2 hA).trans_le hκ)))
    ((mtyp_partial_congr (mtyp_same_embedding e.symm.toElementaryEmbedding _) p).2 hp.1)).map
    e.toElementaryEmbedding
  have h2 : e.toElementaryEmbedding ∘ (e.symm.toElementaryEmbedding ∘ (Subtype.val : A → N)) =
      Subtype.val := funext fun a => e.apply_symm_apply _
  rwa [h2] at h1

/-- The three properties of the big model for the cardinal `κ`: it is `κ⁺`-saturated, each partial
elementary map whose domain has at most `κ` elements extends to an automorphism, and each
elementarily equivalent structure with at most `κ` elements has an elementary embedding. -/
structure MtypIsBig (L : Language.{u, v}) (U : Type w) [L.Structure U] (κ : Cardinal.{w}) :
    Prop where
  /-- The model is `κ⁺`-saturated. -/
  saturated : MtypIsKSaturated L U (Order.succ κ)
  /-- A small partial elementary map extends to an automorphism. -/
  automorphism : ∀ (A : Set U) (f : A → U), MstrIsPartialElementary L A f → #A ≤ κ →
    ∃ σ : U ≃[L] U, ∀ a : A, σ a = f a
  /-- A small structure with the same true sentences has an elementary embedding. -/
  universal : ∀ (N : Type w) [L.Structure N], (N ≅[L] U) → #N ≤ κ → Nonempty (N ↪ₑ[L] U)

theorem mtyp_big_model_aux {M : Type (max u v w)} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{max u v w}} (hκ : ℵ₀ ≤ κ) :
    ∃ (U : Type (max u v w)) (_ : L.Structure U) (_ : M ↪ₑ[L] U), MtypIsBig L U κ := by
  let κ' : Cardinal.{max u v w + 1} := Cardinal.lift.{max u v w + 1} κ
  have hκ' : ℵ₀ ≤ κ' := Cardinal.aleph0_le_lift.2 hκ
  have hsucc : Order.succ κ' = Cardinal.lift.{max u v w + 1} (Order.succ κ) :=
    (Cardinal.lift_succ κ).symm
  have hI : #(Order.succ κ').ord.ToType = Order.succ κ' := Cardinal.mk_ord_toType _
  have : Nonempty (Order.succ κ').ord.ToType := by
    rw [← Cardinal.mk_ne_zero_iff, hI]
    exact (Cardinal.succ_pos κ').ne'
  have hup : ∀ (B : Type (max u v w)) [L.Structure B], ∃ (B' : Type (max u v w + 1))
      (_ : L.Structure B'), Nonempty (B ≃[L] B') ∧
        #B' < Cardinal.univ.{max u v w, max u v w + 1} := by
    intro B _
    obtain ⟨B', iB', hB', h1⟩ := mtyp_shrink.{u, v, max u v w + 1, max u v w} (L := L) (N := B)
      (κ := Cardinal.lift.{max u v w + 1} #B) (by simp)
    refine ⟨B', iB', hB', ?_⟩
    rw [Cardinal.lift_id'.{max u v w, max u v w + 1}] at h1
    rw [h1]
    exact Cardinal.lift_lt_univ' _
  have hdown : ∀ (B : Type (max u v w + 1)) [L.Structure B],
      #B < Cardinal.univ.{max u v w, max u v w + 1} →
        ∃ (B' : Type (max u v w)) (_ : L.Structure B'), Nonempty (B ≃[L] B') := by
    intro B _ hB
    obtain ⟨c, hc⟩ := Cardinal.lt_univ'.1 hB
    obtain ⟨B', iB', hB', -⟩ := mtyp_shrink.{u, v, max u v w, max u v w + 1} (L := L) (N := B)
      (κ := c) (by
        rw [hc]
        simp)
    exact ⟨B', iB', hB'⟩
  obtain ⟨M', iM', ⟨eM⟩, hM'⟩ := hup M
  have : Nonempty M' := ⟨eM (Classical.arbitrary M)⟩
  obtain ⟨N, iN, G, iG, ι, j, hN, -, hne, -, hcov, hQ⟩ := mtyp_long_chain (L := L)
    (Cardinal.IsInaccessible.univ.{max u v w, max u v w + 1}).isRegular
    (fun A B _ _ f => MtypExtendsAll f ∧ ∀ κ, MtypRealizesAll κ f)
    (fun A B C _ _ _ f g h => ⟨h.1.comp g, fun κ => (h.2 κ).comp g⟩)
    (fun A _ _ hA => by
      obtain ⟨A₀, iA₀, ⟨e⟩⟩ := hdown A hA
      have : Nonempty A₀ := ⟨e (Classical.arbitrary A)⟩
      obtain ⟨B₀, iB₀, f, hf, hf'⟩ := mtyp_big_step.{u, v, w} (L := L) (A := A₀)
      obtain ⟨B, iB, ⟨e'⟩, hB⟩ := hup B₀
      exact ⟨B, iB, _, hB, hf.equiv e e', MtypRealizesAll.equiv hf' e e'⟩)
    M' hM' (Order.succ κ').ord.ToType (by
      rw [hI, hsucc]
      exact Cardinal.lift_lt_univ' _)
  have hsat : MtypIsKSaturated L N (Order.succ κ') := mtyp_chain_saturated hκ' hne ι hcov
    fun i k hik => (hQ i k hik).imp fun f hf => ⟨hf.1, hf.2.2 κ'⟩
  have : Nonempty N := ⟨j (Classical.arbitrary M')⟩
  obtain ⟨U, iU, ⟨e⟩⟩ := hdown N hN
  have : Nonempty U := ⟨e (Classical.arbitrary N)⟩
  have hU : MtypIsKSaturated L U (Order.succ κ) := hsat.equiv e (by
    rw [hsucc]
    simp)
  refine ⟨U, iU, e.toElementaryEmbedding.comp (j.comp eM.toElementaryEmbedding), hU, ?_, ?_⟩
  · intro A f hf hA
    have h1 : MtypSame L (fun a : A => e.symm.toElementaryEmbedding a)
        fun a : A => e.symm.toElementaryEmbedding (f a) :=
      (mtyp_same_embedding e.symm.toElementaryEmbedding _).trans
        (MtypSame.trans (fun φ => mstr_partial_formula hf φ id)
          (mtyp_same_embedding e.symm.toElementaryEmbedding f).symm)
    obtain ⟨σ, hσ⟩ := mtyp_chain_automorphism hκ' ι hcov
      (fun i k hik => (hQ i k hik).imp fun f hf => ⟨hf.1, hf.2.1⟩) h1.pairs (by
        exact (mtyp_range_le.{max u v w, max u v w + 1} _).trans (Cardinal.lift_le.2 hA))
    refine ⟨(e.comp σ).comp e.symm, fun a => ?_⟩
    have h2 : σ (e.symm a) = e.symm (f a) := hσ _ ⟨a, rfl⟩
    change e (σ (e.symm a)) = f a
    rw [h2]
    exact e.apply_symm_apply _
  · intro K _ hK hKκ
    have : Nonempty K := hK.nonempty_iff.2 inferInstance
    obtain ⟨g, -⟩ := (mtyp_extend_many (hκ.trans (Order.le_succ κ)) hU
      (mstr_empty_partial hK fun a => (a.2 : False).elim) (Cardinal.lift_lt.2 (by
        rw [Cardinal.mk_eq_zero]
        exact Cardinal.succ_pos κ))).2 (Cardinal.lift_le.2 (hKκ.trans (Order.le_succ κ)))
    exact ⟨g⟩

/-- Each structure has an elementary extension with the three properties of a big model. -/
theorem mtyp_big_exists {M : Type w} [L.Structure M] [Nonempty M] {κ : Cardinal.{max u v w w'}}
    (hL : Cardinal.lift.{max w w'} (mstrSize L) ≤ κ) :
    ∃ (U : Type (max u v w w')) (_ : L.Structure U) (_ : M ↪ₑ[L] U), MtypIsBig L U κ := by
  have hκ : ℵ₀ ≤ κ := (Cardinal.aleph0_le_lift.2 (le_max_left _ _)).trans hL
  obtain ⟨K, iK, ⟨e⟩, -⟩ := mtyp_shrink.{u, v, max u v w w', w} (L := L) (N := M)
    (κ := Cardinal.lift.{max u v w'} #M) (by simp)
  have : Nonempty K := ⟨e (Classical.arbitrary M)⟩
  obtain ⟨U, iU, f, hU⟩ := mtyp_big_model_aux.{u, v, max w w'} (L := L) (M := K) hκ
  exact ⟨U, iU, f.comp e.toElementaryEmbedding, hU⟩

/-- **The big model.** "Let `𝔐` be an `𝓛`-structure and `κ ≥ |𝓛|` a cardinal. There is an elementary
extension `𝔘` of `𝔐` with three properties. 1. `𝔘` is `κ⁺`-saturated. 2. Each partial elementary map
`f : A → U` from `𝔘` to `𝔘` with `|A| ≤ κ` extends to an automorphism of `𝔘`. 3. Each `𝔑 ≡ 𝔐` with
`|N| ≤ κ` has an elementary embedding into `𝔘`."

In Lean: `mstrSize L` is the size of the language, which is infinite. The structure `𝔘` lives in a
universe that holds the language, the structure `𝔐` and the cardinal `κ`, and `𝔑` lives there
too. -/
@[book "thm:mtyp-big-model"]
theorem mtyp_big_model {M : Type w} [L.Structure M] [Nonempty M] {κ : Cardinal.{max u v w w'}}
    (hL : Cardinal.lift.{max w w'} (mstrSize L) ≤ κ) :
    ∃ (U : Type (max u v w w')) (_ : L.Structure U) (_ : M ↪ₑ[L] U),
      MtypIsKSaturated L U (Order.succ κ) ∧
      (∀ (A : Set U) (f : A → U), MstrIsPartialElementary L A f → #A ≤ κ →
        ∃ σ : U ≃[L] U, ∀ a : A, σ a = f a) ∧
      ∀ (N : Type (max u v w w')) [L.Structure N], (N ≅[L] M) → #N ≤ κ →
        Nonempty (N ↪ₑ[L] U) := by
  obtain ⟨U, iU, g, hU⟩ := mtyp_big_exists.{u, v, w, w'} (L := L) (M := M) hL
  exact ⟨U, iU, g, hU.saturated, hU.automorphism, fun N _ hN hc =>
    hU.universal N (hN.trans g.elementarilyEquivalent) hc⟩

/-- **The big model convention.** "Fix a complete theory `T` with infinite models and a cardinal
`κ ≥ |𝓛|` that is at least the size of each set that the argument needs. A **big model** of `T` is a
model `𝕌` with the properties of the theorem on the big model for `κ`."

In Lean: `MtypIsBig` is the three properties. The size of `κ` is an assumption of the theorems that
use the definition.

Partial: This declaration is the big model. The small sets are `MtypIsSmall`, and the models inside
the big model are `MtypIsSmallModel`. -/
@[book "def:mtyp-big-model"]
def MtypIsBigModel (T : L.Theory) (U : Type w) [L.Structure U] (κ : Cardinal.{w}) : Prop :=
  T.IsComplete ∧ U ⊨ T ∧ Infinite U ∧
    Cardinal.lift.{w} (mstrSize L) ≤ Cardinal.lift.{max u v} κ ∧ MtypIsBig L U κ

/-- **The big model convention.** "A set is *small* if its size is at most `κ`."

Partial: This declaration is the small sets, which are also the parameter sets. The big model is
`MtypIsBigModel`, and the models inside the big model are `MtypIsSmallModel`. -/
@[book "def:mtyp-big-model"]
def MtypIsSmall {U : Type w} (κ : Cardinal.{w}) (A : Set U) : Prop :=
  #A ≤ κ

/-- **The big model convention.** "A *model* is a small elementary substructure of `𝕌`, and
parameter sets are small subsets of `U`."

Partial: This declaration is the models inside the big model. The big model is `MtypIsBigModel`, and
the small sets, which are the parameter sets, are `MtypIsSmall`. -/
@[book "def:mtyp-big-model"]
def MtypIsSmallModel {U : Type w} [L.Structure U] (κ : Cardinal.{w})
    (S : L.ElementarySubstructure U) : Prop :=
  MtypIsSmall κ (S : Set U)

end Math3.F8
