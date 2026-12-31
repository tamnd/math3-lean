/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch07Orders

/-!
# F8 Chapter 7: types in a dense order are cuts

A complete type in one variable over a set `A` of a dense linear order without endpoints is the
type of an element of `A` or the type of a cut of `A`.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Cardinal

universe w w'

/-- A cut of a linearly ordered set `A` is a pair `(L, U)` of sets with `L ∪ U = A` and
`L ∩ U = ∅`, such that each element of `L` is below each element of `U`. -/
@[ext]
structure MtypCut (A : Type w) [LinearOrder A] where
  /-- The lower set of the cut. -/
  lower : Set A
  /-- The upper set of the cut. -/
  upper : Set A
  union : lower ∪ upper = Set.univ
  inter : lower ∩ upper = ∅
  lt : ∀ a ∈ lower, ∀ b ∈ upper, a < b

/-- The formula `a < x` with the parameter `a`. -/
def mtypAbove {A : Type w} (a : A) : Language.order.Formula (A ⊕ Fin 1) :=
  Term.lt (n := 0) (Term.var (Sum.inl (Sum.inl a))) (Term.var (Sum.inl (Sum.inr 0)))

/-- The formula `x < a` with the parameter `a`. -/
def mtypBelow {A : Type w} (a : A) : Language.order.Formula (A ⊕ Fin 1) :=
  Term.lt (n := 0) (Term.var (Sum.inl (Sum.inr 0))) (Term.var (Sum.inl (Sum.inl a)))

/-- The set `Σ(x) = {a < x : a ∈ L} ∪ {x < a : a ∈ U}` of a cut `(L, U)`. -/
def MtypCut.sigma {A : Type w} [LinearOrder A] (C : MtypCut A) :
    Set (Language.order.Formula (A ⊕ Fin 1)) :=
  mtypAbove '' C.lower ∪ mtypBelow '' C.upper

section Cuts

variable {M : Type w} [LinearOrder M] [Language.order.Structure M]
  [Language.order.OrderedStructure M]

theorem mtyp_realize_above {A : Type w'} (c : A → M) (x : Fin 1 → M) (a : A) :
    (mtypAbove a).Realize (Sum.elim c x) ↔ c a < x 0 :=
  Term.realize_lt

theorem mtyp_realize_below {A : Type w'} (c : A → M) (x : Fin 1 → M) (a : A) :
    (mtypBelow a).Realize (Sum.elim c x) ↔ x 0 < c a :=
  Term.realize_lt

variable [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]

/-- A complete type over a set of a dense order is realized in some dense order. -/
theorem mtyp_cut_realize {A : Set M} {p : Set (Language.order.Formula (A ⊕ Fin 1))}
    (hp : MtypIsComplete (Subtype.val : A → M) p) :
    ∃ (N : Type w) (_ : LinearOrder N) (_ : Language.order.Structure N)
      (_ : Language.order.OrderedStructure N) (_ : DenselyOrdered N) (_ : NoMinOrder N)
      (_ : NoMaxOrder N) (f : M ↪ₑ[Language.order] N) (x : Fin 1 → N),
      mtypTp Language.order (f ∘ (Subtype.val : A → M)) x = p := by
  obtain ⟨N, iN, f, hN⟩ := mtyp_realize_family (ι := Unit) (P := fun _ => A)
    (β := fun _ => Fin 1) (fun _ => (Subtype.val : A → M)) (fun _ => p) fun _ => hp.1
  obtain ⟨x, hx⟩ := hN ()
  have : Nonempty N := ‹Nonempty M›.map f
  have : N ⊨ Language.order.dlo := (f.theory_model_iff _).1 inferInstance
  obtain ⟨i1, i2, i3, i4, i5⟩ := mtyp_dlo_order N
  exact ⟨N, i1, iN, i2, i3, i4, i5, f, x,
    ((mtyp_complete_congr (c := f ∘ (Subtype.val : A → M)) (fun φ => f.map_formula φ _) p).2
      hp).realizes_iff.1 hx⟩

/-- A complete type is fixed by its formulas `a < x` and `x < a`. -/
theorem mtyp_cut_unique {A : Set M} {p q : Set (Language.order.Formula (A ⊕ Fin 1))}
    (hp : MtypIsComplete (Subtype.val : A → M) p) (hq : MtypIsComplete (Subtype.val : A → M) q)
    (h1 : ∀ a : A, mtypAbove a ∈ p ↔ mtypAbove a ∈ q)
    (h2 : ∀ a : A, mtypBelow a ∈ p ↔ mtypBelow a ∈ q) : p = q := by
  obtain ⟨N, _, _, _, _, _, _, f, x, rfl⟩ := mtyp_cut_realize hp
  obtain ⟨K, _, _, _, _, _, _, g, y, rfl⟩ := mtyp_cut_realize hq
  have : Nonempty N := ‹Nonempty M›.map f
  have : Nonempty K := ‹Nonempty M›.map g
  refine mtyp_same_iff_tp.1 (mtyp_dlo_same ?_)
  have h3 : ∀ a b : M, f a ≤ f b ↔ g a ≤ g b := fun a b =>
    (((mtyp_same_embedding f id).trans (mtyp_same_embedding g id).symm).sameQF).order a b
  have h4 : ∀ a : A, f a < x 0 ↔ g a < y 0 := fun a =>
    (mtyp_realize_above _ x a).symm.trans ((h1 a).trans (mtyp_realize_above _ y a))
  have h5 : ∀ a : A, x 0 < f a ↔ y 0 < g a := fun a =>
    (mtyp_realize_below _ x a).symm.trans ((h2 a).trans (mtyp_realize_below _ y a))
  rintro (a | i) (b | j)
  · exact h3 a b
  · obtain rfl := Subsingleton.elim j 0
    exact not_lt.symm.trans ((not_congr (h5 a)).trans not_lt)
  · obtain rfl := Subsingleton.elim i 0
    exact not_lt.symm.trans ((not_congr (h4 b)).trans not_lt)
  · obtain rfl := Subsingleton.elim i j
    exact iff_of_true le_rfl le_rfl

omit [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] in
theorem mtyp_cut_not_both {A : Set M} {p : Set (Language.order.Formula (A ⊕ Fin 1))}
    (hp : MtypIsComplete (Subtype.val : A → M) p) {a : A} (h1 : mtypAbove a ∈ p)
    (h2 : mtypBelow a ∈ p) : False := by
  obtain ⟨x, hx⟩ := hp.1 {mtypAbove a, mtypBelow a}
    (Set.insert_subset h1 (Set.singleton_subset_iff.2 h2)) ((Set.finite_singleton _).insert _)
  exact lt_asymm ((mtyp_realize_above _ x a).1 (hx _ (Set.mem_insert _ _)))
    ((mtyp_realize_below _ x a).1 (hx _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- The set `Σ` of a cut is a partial type. -/
theorem mtyp_cut_partial {A : Set M} (C : MtypCut A) :
    MtypIsPartial (Subtype.val : A → M) C.sigma := by
  intro Γ hΓ hf
  let F : A ⊕ A → Language.order.Formula (A ⊕ Fin 1) := Sum.elim mtypAbove mtypBelow
  have h1 : C.sigma = F '' (Sum.inl '' C.lower ∪ Sum.inr '' C.upper) := by
    rw [Set.image_union, Set.image_image, Set.image_image]
    rfl
  obtain ⟨t, ht, htf, rfl⟩ := (Set.exists_subset_image_finite_and (p := fun t => t = Γ)).1
    ⟨Γ, h1 ▸ hΓ, hf, rfl⟩
  have hl : {a : A | Sum.inl a ∈ t}.Finite := htf.preimage Sum.inl_injective.injOn
  have hu : {a : A | Sum.inr a ∈ t}.Finite := htf.preimage Sum.inr_injective.injOn
  obtain ⟨d, h2, h3⟩ := Order.exists_between_finsets (hl.image Subtype.val).toFinset
    (hu.image Subtype.val).toFinset (by
      intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := (Set.Finite.mem_toFinset _).1 hx
      obtain ⟨b, hb, rfl⟩ := (Set.Finite.mem_toFinset _).1 hy
      have h4 : a ∈ C.lower := by
        rcases ht ha with ⟨a', h5, h6⟩ | ⟨a', h5, h6⟩
        · exact Sum.inl_injective h6 ▸ h5
        · exact absurd h6 (by simp)
      have h7 : b ∈ C.upper := by
        rcases ht hb with ⟨a', h5, h6⟩ | ⟨a', h5, h6⟩
        · exact absurd h6 (by simp)
        · exact Sum.inr_injective h6 ▸ h5
      exact C.lt a h4 b h7)
  refine ⟨fun _ => d, ?_⟩
  rintro _ ⟨a | a, ha, rfl⟩
  · exact (mtyp_realize_above _ _ a).2
      (h2 _ ((Set.Finite.mem_toFinset _).2 (Set.mem_image_of_mem _ ha)))
  · exact (mtyp_realize_below _ _ a).2
      (h3 _ ((Set.Finite.mem_toFinset _).2 (Set.mem_image_of_mem _ ha)))

theorem MtypCut.mem_or {A : Type w'} [LinearOrder A] (C : MtypCut A) (a : A) :
    a ∈ C.lower ∨ a ∈ C.upper :=
  (Set.ext_iff.1 C.union a).2 (Set.mem_univ a)

omit [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] in
/-- The formulas of a complete type that contains the set `Σ` of a cut. -/
theorem mtyp_cut_mem {A : Set M} {C : MtypCut A} {p : Set (Language.order.Formula (A ⊕ Fin 1))}
    (hp : MtypIsComplete (Subtype.val : A → M) p) (h : C.sigma ⊆ p) (a : A) :
    (mtypAbove a ∈ p ↔ a ∈ C.lower) ∧ (mtypBelow a ∈ p ↔ a ∈ C.upper) := by
  have h1 : a ∈ C.lower → mtypAbove a ∈ p := fun ha => h (Or.inl (Set.mem_image_of_mem _ ha))
  have h2 : a ∈ C.upper → mtypBelow a ∈ p := fun ha => h (Or.inr (Set.mem_image_of_mem _ ha))
  exact ⟨⟨fun h3 => (C.mem_or a).resolve_right fun h4 => mtyp_cut_not_both hp h3 (h2 h4), h1⟩,
    ⟨fun h3 => (C.mem_or a).resolve_left fun h4 => mtyp_cut_not_both hp (h1 h4) h3, h2⟩⟩

/-- **Types in a dense order are cuts.** "Let `𝔐` be a dense linear order without endpoints and
`A ⊆ M`. For a cut `(L, U)` of `A` let `Σ(x) = {a < x : a ∈ L} ∪ {x < a : a ∈ U}`. Then `Σ` lies in
exactly one complete type `p_{L,U} ∈ S₁(A)`. The set `S₁(A)` consists of the types `tp(a/A)` for
`a ∈ A` and the types `p_{L,U}` for the cuts of `A`, and all these types are different."

In Lean: `C.sigma` is the set `Σ` of the cut `C`, and `q C` is the type `p_{L,U}`. The last clause
says that the map which sends an element `a` to `tp(a/A)` and a cut `C` to `q C` is injective. -/
@[book "prop:mtyp-cuts"]
theorem mtyp_cuts (A : Set M) :
    ∃ q : MtypCut A → Set (Language.order.Formula (A ⊕ Fin 1)),
      (∀ (C : MtypCut A) (p : Set (Language.order.Formula (A ⊕ Fin 1))),
        MtypIsComplete (Subtype.val : A → M) p ∧ C.sigma ⊆ p ↔ p = q C) ∧
      {p | MtypIsComplete (Subtype.val : A → M) p} =
        Set.range (fun a : A => mtypTp Language.order (Subtype.val : A → M)
          fun _ : Fin 1 => (a : M)) ∪ Set.range q ∧
      Function.Injective (Sum.elim (fun a : A => mtypTp Language.order (Subtype.val : A → M)
        fun _ : Fin 1 => (a : M)) q) := by
  choose q hq using fun C : MtypCut A => (mtyp_cut_partial C).exists_complete
  have hq1 : ∀ C, MtypIsComplete (Subtype.val : A → M) (q C) := fun C => (hq C).2
  have hq2 : ∀ C, C.sigma ⊆ q C := fun C => (hq C).1
  have key : ∀ (C : MtypCut A) (p : Set (Language.order.Formula (A ⊕ Fin 1))),
      MtypIsComplete (Subtype.val : A → M) p ∧ C.sigma ⊆ p ↔ p = q C := by
    refine fun C p => ⟨fun h => ?_, fun h => h ▸ ⟨hq1 C, hq2 C⟩⟩
    exact mtyp_cut_unique h.1 (hq1 C)
      (fun a => (mtyp_cut_mem h.1 h.2 a).1.trans (mtyp_cut_mem (hq1 C) (hq2 C) a).1.symm)
      (fun a => (mtyp_cut_mem h.1 h.2 a).2.trans (mtyp_cut_mem (hq1 C) (hq2 C) a).2.symm)
  refine ⟨q, key, ?_, ?_⟩
  · refine Set.Subset.antisymm (fun p hp => ?_) (Set.union_subset ?_ ?_)
    · obtain ⟨N, _, _, _, _, _, _, f, x, hx⟩ := mtyp_cut_realize hp
      by_cases hA : ∃ a : A, f a = x 0
      · obtain ⟨a, ha⟩ := hA
        refine Or.inl ⟨a, (mtyp_tp_embedding f _ _).symm.trans ((congrArg
          (mtypTp Language.order (f ∘ (Subtype.val : A → M))) (funext fun i => ?_)).trans hx)⟩
        rw [Subsingleton.elim i 0]
        exact ha
      · push Not at hA
        have hf : ∀ a b : A, f a < f b → a < b := fun a b hab =>
          lt_of_not_ge fun hba => absurd (((mtyp_same_embedding f id).sameQF.order b a).2 hba)
            (not_le_of_gt hab)
        let C : MtypCut A :=
          { lower := {a | f a < x 0}
            upper := {a | x 0 < f a}
            union := Set.eq_univ_of_forall fun a => lt_or_gt_of_ne (hA a)
            inter := Set.eq_empty_of_forall_notMem fun a ha => lt_asymm ha.1 ha.2
            lt := fun a ha b hb => hf a b (lt_trans ha hb) }
        refine Or.inr ⟨C, ((key C p).1 ⟨hp, ?_⟩).symm⟩
        rw [← hx]
        rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact (mtyp_realize_above _ x a).2 ha
        · exact (mtyp_realize_below _ x a).2 ha
    · rintro _ ⟨a, rfl⟩
      exact mtyp_tp_complete _ _
    · rintro _ ⟨C, rfl⟩
      exact hq1 C
  · have h1 : ∀ a b : A, mtypAbove b ∈ mtypTp Language.order (Subtype.val : A → M)
        (fun _ : Fin 1 => (a : M)) ↔ b < a := fun a b => mtyp_realize_above _ _ b
    have h2 : ∀ a b : A, mtypBelow b ∈ mtypTp Language.order (Subtype.val : A → M)
        (fun _ : Fin 1 => (a : M)) ↔ a < b := fun a b => mtyp_realize_below _ _ b
    have h3 : ∀ (a : A) (C : MtypCut A), mtypTp Language.order (Subtype.val : A → M)
        (fun _ : Fin 1 => (a : M)) ≠ q C := by
      intro a C h
      rcases C.mem_or a with ha | ha
      · exact lt_irrefl a ((h1 a a).1 (h ▸ (mtyp_cut_mem (hq1 C) (hq2 C) a).1.2 ha))
      · exact lt_irrefl a ((h2 a a).1 (h ▸ (mtyp_cut_mem (hq1 C) (hq2 C) a).2.2 ha))
    rintro (a | C) (b | D) hab
    · refine congrArg _ (le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_))
      · exact lt_irrefl b ((h1 b b).1 ((Set.ext_iff.1 hab _).1 ((h1 a b).2 h)))
      · exact lt_irrefl b ((h2 b b).1 ((Set.ext_iff.1 hab _).1 ((h2 a b).2 h)))
    · exact absurd hab (h3 a D)
    · exact absurd hab.symm (h3 b C)
    · have hab' : q C = q D := hab
      refine congrArg _ (MtypCut.ext (Set.ext fun a => ?_) (Set.ext fun a => ?_))
      · rw [← (mtyp_cut_mem (hq1 C) (hq2 C) a).1, hab', (mtyp_cut_mem (hq1 D) (hq2 D) a).1]
      · rw [← (mtyp_cut_mem (hq1 C) (hq2 C) a).2, hab', (mtyp_cut_mem (hq1 D) (hq2 D) a).2]

end Cuts

end Math3.F8
