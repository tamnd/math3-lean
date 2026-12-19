/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.SetTheory.Ordinal.Basic
import Math3.F3.Ch02RelationsNaturals

/-!
# F3 Chapter 3: well-orders and ordinals

This module states and proves the results of Chapter 3 of the volume F3.

* Well-orders, their basic facts, and the lexicographic product.
* Order isomorphisms and initial segments; the rigidity of well-orders and their comparison.
* Von Neumann ordinals: their elements, trichotomy, least elements, suprema.
* Each well-order is isomorphic to exactly one ordinal, its order type.
* Successor and limit ordinals, the paradox of Burali-Forti, and bounded classes of ordinals.
* Countable linear orders embed in `ℚ`.

A well-order on a set `W` is a relation `r` on a type `α` with an instance `IsWellOrder α r` of
Mathlib, after `isWellOrderOn_iff`. The segment `W_a` is the relation `r` restricted to
`segBelow r a`. An ordinal is a set `x : ZFSet` with `x.IsOrdinal`, after `isOrdinalSet_iff`. Each
declaration that carries a statement of the book quotes it in its docstring and has the attribute
`@[book "<label>"]` with the label of the book.
-/

namespace Math3.F3

universe u v

open ZFSet Ordinal

section WellOrder

variable {α : Type u} {β : Type v}

/-! ### Well-orders -/

/-- **Definition (Well-order).** A well-order on a set `W` is a strict linear order `<` on `W` such
that each nonempty subset of `W` has a least element.

In Lean: `W` is a type `α` and `<` is a relation `r`. The four conditions are irreflexivity,
transitivity, trichotomy and least elements. -/
@[book "def:wo-well-order"]
def IsWellOrderOn (r : α → α → Prop) : Prop :=
  (∀ a, ¬r a a) ∧ (∀ a b c, r a b → r b c → r a c) ∧ (∀ a b, r a b ∨ a = b ∨ r b a) ∧
    ∀ s : Set α, s.Nonempty → ∃ a ∈ s, ∀ b ∈ s, a = b ∨ r a b

/-- A well-order of the book is a well-order `IsWellOrder` of Mathlib. -/
theorem isWellOrderOn_iff (r : α → α → Prop) : IsWellOrderOn r ↔ IsWellOrder α r := by
  constructor
  · rintro ⟨hirr, htrans, htri, hmin⟩
    have wf : WellFounded r := WellFounded.wellFounded_iff_has_min.2 fun s hs => by
      obtain ⟨a, ha, h⟩ := hmin s hs
      refine ⟨a, ha, fun b hb hba => ?_⟩
      rcases h b hb with rfl | hab
      · exact hirr _ hba
      · exact hirr _ (htrans _ _ _ hab hba)
    exact
      { trichotomous := fun a b h1 h2 => by
          rcases htri a b with h | h | h
          exacts [absurd h h1, h, absurd h h2]
        wf := wf }
  · intro h
    refine ⟨fun a => irrefl_of r a, fun a b c => trans_of r, fun a b => trichotomous_of r a b,
      fun s hs => ?_⟩
    obtain ⟨a, ha, hmin⟩ := h.wf.has_min s hs
    refine ⟨a, ha, fun b hb => ?_⟩
    rcases trichotomous_of r a b with hab | hab | hab
    exacts [Or.inr hab, Or.inl hab, absurd hab (hmin b hb)]

/-- **Proposition (Facts about well-orders).** Let `(W, <)` be a well-ordered set.

1. Each subset `A` of `W` is well-ordered by the restriction of `<` to `A`.
2. If `W` is nonempty, it has a least element.
3. Each element `x` that is not the greatest element of `W` has an immediate successor: an element
   `x' > x` with no element strictly between `x` and `x'`.
4. There is no sequence `x₀ > x₁ > x₂ > …` in `W`. -/
@[book "prop:wo-basic-facts"]
theorem wellOrder_basic_facts (r : α → α → Prop) [IsWellOrder α r] :
    (∀ A : Set α, IsWellOrder {x // x ∈ A} (Subrel r (· ∈ A))) ∧
      (Nonempty α → ∃ a, ∀ b, a = b ∨ r a b) ∧
      (∀ x, (∃ y, r x y) → ∃ x', r x x' ∧ ∀ z, ¬(r x z ∧ r z x')) ∧
      ¬∃ f : ℕ → α, ∀ n, r (f (n + 1)) (f n) := by
  have hwf : WellFounded r := IsWellOrder.wf
  refine ⟨fun A => inferInstance, fun ⟨a₀⟩ => ?_, fun x ⟨y, hy⟩ => ?_, ?_⟩
  · obtain ⟨a, -, h⟩ := hwf.has_min Set.univ ⟨a₀, trivial⟩
    refine ⟨a, fun b => ?_⟩
    rcases trichotomous_of r a b with hab | hab | hab
    exacts [Or.inr hab, Or.inl hab, absurd hab (h b trivial)]
  · obtain ⟨x', hx', h⟩ := hwf.has_min {y | r x y} ⟨y, hy⟩
    exact ⟨x', hx', fun z hz => h z hz.1 hz.2⟩
  · rintro ⟨f, hf⟩
    obtain ⟨_, ⟨n, rfl⟩, h⟩ := hwf.has_min (Set.range f) ⟨f 0, 0, rfl⟩
    exact h _ ⟨n + 1, rfl⟩ (hf n)

/-- **Proposition (Products of well-orders).** If `A` and `B` are well-ordered, then `A × B` with
the lexicographic order is well-ordered. -/
@[book "prop:wo-lex-product"]
theorem isWellOrder_lex (r : α → α → Prop) (s : β → β → Prop) [IsWellOrder α r]
    [IsWellOrder β s] : IsWellOrder (α × β) (Prod.Lex r s) :=
  inferInstance

/-! ### Isomorphisms and segments -/

/-- **Definition (Order isomorphism).** A map `f : A → B` is increasing if `x <_A y` implies
`f(x) <_B f(y)`. -/
@[book "def:wo-isomorphism"]
def IsIncreasing (r : α → α → Prop) (s : β → β → Prop) (f : α → β) : Prop :=
  ∀ x y, r x y → s (f x) (f y)

/-- **Definition (Order isomorphism).** Let `(A, <_A)` and `(B, <_B)` be strict linear orders. An
order isomorphism is an increasing bijection `f : A → B`. -/
@[book "def:wo-isomorphism"]
def IsOrderIsomorphism (r : α → α → Prop) (s : β → β → Prop) (f : α → β) : Prop :=
  IsIncreasing r s f ∧ Function.Bijective f

/-- An order isomorphism of the book between strict linear orders is a relation isomorphism
`r ≃r s` of Mathlib. -/
theorem isOrderIsomorphism_iff (r : α → α → Prop) (s : β → β → Prop) [Std.Trichotomous r]
    [Std.Asymm s] (f : α → β) : IsOrderIsomorphism r s f ↔ ∃ e : r ≃r s, ⇑e = f := by
  constructor
  · rintro ⟨hinc, hbij⟩
    refine ⟨⟨Equiv.ofBijective f hbij, fun {x y} => ⟨fun h => ?_, hinc x y⟩⟩, rfl⟩
    change s (f x) (f y) at h
    rcases trichotomous_of r x y with hxy | rfl | hyx
    · exact hxy
    · exact absurd h (asymm h)
    · exact absurd h (asymm (hinc y x hyx))
  · rintro ⟨e, rfl⟩
    exact ⟨fun x y h => e.map_rel_iff.2 h, e.bijective⟩

/-- **Definition (Initial segment).** Let `(W, <)` be a linear order. A subset `I ⊆ W` is an initial
segment of `W` if it is closed downward: if `y ∈ I` and `x < y`, then `x ∈ I`. It is proper if
`I ≠ W`. -/
@[book "def:wo-initial-segment"]
def IsInitialSegment (r : α → α → Prop) (I : Set α) : Prop :=
  ∀ y ∈ I, ∀ x, r x y → x ∈ I

/-- **Definition (Initial segment).** For `a ∈ W`, the segment below `a` is
`W_a = {x ∈ W : x < a}`. -/
@[book "def:wo-initial-segment"]
def segBelow (r : α → α → Prop) (a : α) : Set α :=
  {x | r x a}

/-- The order type of the segment `W_a` is `typein r a`. -/
theorem type_segBelow (r : α → α → Prop) [IsWellOrder α r] (a : α) :
    type (Subrel r (· ∈ segBelow r a)) = typein r a :=
  type_subrel r a

/-- **Proposition (Segments of a well-order).** Let `W` be well-ordered. Each proper initial segment
`I` of `W` is `W_a`, where `a` is the least element of `W \ I`. -/
@[book "prop:wo-segments-are-wa"]
theorem segments_are_segBelow (r : α → α → Prop) [IsWellOrder α r] {I : Set α}
    (hI : IsInitialSegment r I) (hI' : I ≠ Set.univ) :
    ∃ a, a ∉ I ∧ (∀ b, b ∉ I → a = b ∨ r a b) ∧ I = segBelow r a := by
  have hwf : WellFounded r := IsWellOrder.wf
  obtain ⟨a, ha, hmin⟩ := hwf.has_min Iᶜ (Set.nonempty_compl.2 hI')
  refine ⟨a, ha, fun b hb => ?_, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rcases trichotomous_of r a b with h | h | h
    exacts [Or.inr h, Or.inl h, absurd h (hmin b hb)]
  · rcases trichotomous_of r x a with h | rfl | h
    · exact h
    · exact absurd hx ha
    · exact absurd (hI x hx a h) ha
  · by_contra hxI
    exact hmin x hxI hx

/-- **Lemma (Increasing maps go up).** Let `W` be well-ordered and let `f : W → W` be increasing.
Then `f(x) ≥ x` for each `x ∈ W`.

In Lean: `f(x) ≥ x` reads `¬ f(x) < x`, which is the same in a linear order. -/
@[book "lem:wo-increasing"]
theorem not_lt_of_increasing (r : α → α → Prop) [IsWellOrder α r] {f : α → α}
    (hf : IsIncreasing r r f) (x : α) : ¬r (f x) x := by
  intro h
  obtain ⟨m, hm, hmin⟩ := (IsWellOrder.wf : WellFounded r).has_min {x | r (f x) x} ⟨x, h⟩
  exact hmin (f m) (hf _ _ hm) hm

/-- **Proposition (No well-order is a segment of itself).** A well-ordered set `W` is not isomorphic
to `W_a` for any `a ∈ W`. More generally, it is not isomorphic to any subset of `W_a`. -/
@[book "prop:wo-no-segment-iso"]
theorem no_segment_iso (r : α → α → Prop) [IsWellOrder α r] (a : α) :
    IsEmpty (r ≃r Subrel r (· ∈ segBelow r a)) ∧
      ∀ A : Set α, A ⊆ segBelow r a → IsEmpty (r ≃r Subrel r (· ∈ A)) := by
  have key : ∀ A : Set α, A ⊆ segBelow r a → IsEmpty (r ≃r Subrel r (· ∈ A)) := by
    intro A hA
    refine ⟨fun e => ?_⟩
    exact not_lt_of_increasing r (f := fun x => (e x).1) (fun x y h => e.map_rel_iff.2 h) a
      (hA (e a).2)
  exact ⟨key _ subset_rfl, key⟩

/-- **Proposition (Isomorphisms are unique).** If `A` and `B` are well-ordered and `A ≅ B`, then
there is only one isomorphism `f : A → B`. In particular, the only isomorphism of `A` onto itself
is the identity. -/
@[book "prop:wo-iso-unique"]
theorem iso_unique (r : α → α → Prop) (s : β → β → Prop) [IsWellOrder α r] [IsWellOrder β s] :
    (∀ f g : r ≃r s, f = g) ∧ ∀ h : r ≃r r, h = RelIso.refl r :=
  ⟨fun f g => RelIso.ext fun a => InitialSeg.eq f.toInitialSeg g.toInitialSeg a,
    fun h => RelIso.ext fun a => InitialSeg.eq h.toInitialSeg (RelIso.refl r).toInitialSeg a⟩

/-- **Proposition (Segments of different points differ).** Let `W` be well-ordered and let
`a, b ∈ W`. If `W_a ≅ W_b`, then `a = b`. -/
@[book "prop:wo-segments-distinct"]
theorem segments_distinct (r : α → α → Prop) [IsWellOrder α r] {a b : α}
    (h : Nonempty (Subrel r (· ∈ segBelow r a) ≃r Subrel r (· ∈ segBelow r b))) : a = b := by
  rw [← typein_inj r, ← type_segBelow r a, ← type_segBelow r b]
  exact type_eq.2 h

/-- **Theorem (Comparison of well-orders).** Let `A` and `B` be well-ordered sets. Then exactly one
of these holds: `A ≅ B`; `A ≅ B_b` for some `b ∈ B`; `A_a ≅ B` for some `a ∈ A`. In each case the
isomorphism is unique, and in case 2 or 3 the point `b` or `a` is unique. -/
@[book "thm:wo-comparison"]
theorem comparison {α β : Type u} (r : α → α → Prop) (s : β → β → Prop) [IsWellOrder α r]
    [IsWellOrder β s] :
    (Nonempty (r ≃r s) ∨ (∃ b, Nonempty (r ≃r Subrel s (· ∈ segBelow s b))) ∨
        ∃ a, Nonempty (Subrel r (· ∈ segBelow r a) ≃r s)) ∧
      ¬(Nonempty (r ≃r s) ∧ ∃ b, Nonempty (r ≃r Subrel s (· ∈ segBelow s b))) ∧
      ¬(Nonempty (r ≃r s) ∧ ∃ a, Nonempty (Subrel r (· ∈ segBelow r a) ≃r s)) ∧
      ¬((∃ b, Nonempty (r ≃r Subrel s (· ∈ segBelow s b))) ∧
        ∃ a, Nonempty (Subrel r (· ∈ segBelow r a) ≃r s)) ∧
      (∀ f g : r ≃r s, f = g) ∧
      (∀ b (f g : r ≃r Subrel s (· ∈ segBelow s b)), f = g) ∧
      (∀ a (f g : Subrel r (· ∈ segBelow r a) ≃r s), f = g) ∧
      (∀ b b', Nonempty (r ≃r Subrel s (· ∈ segBelow s b)) →
        Nonempty (r ≃r Subrel s (· ∈ segBelow s b')) → b = b') ∧
      ∀ a a', Nonempty (Subrel r (· ∈ segBelow r a) ≃r s) →
        Nonempty (Subrel r (· ∈ segBelow r a') ≃r s) → a = a' := by
  have h1 : Nonempty (r ≃r s) ↔ type r = type s := type_eq.symm
  have h2 : ∀ b, Nonempty (r ≃r Subrel s (· ∈ segBelow s b)) ↔ type r = typein s b := fun b => by
    rw [← type_segBelow s b, type_eq]
  have h3 : ∀ a, Nonempty (Subrel r (· ∈ segBelow r a) ≃r s) ↔ typein r a = type s := fun a => by
    rw [← type_segBelow r a, type_eq]
  have hr := typein_lt_type r
  have hs := typein_lt_type s
  refine ⟨?_, ?_, ?_, ?_, (iso_unique r s).1, fun b => (iso_unique _ _).1,
    fun a => (iso_unique _ _).1, ?_, ?_⟩
  · rcases lt_trichotomy (type r) (type s) with h | h | h
    · obtain ⟨b, hb⟩ := typein_surj s h
      exact Or.inr (Or.inl ⟨b, (h2 b).2 hb.symm⟩)
    · exact Or.inl (h1.2 h)
    · obtain ⟨a, ha⟩ := typein_surj r h
      exact Or.inr (Or.inr ⟨a, (h3 a).2 ha⟩)
  · rintro ⟨e, b, hb⟩
    have := (h2 b).1 hb
    rw [h1.1 e] at this
    exact (hs b).ne this.symm
  · rintro ⟨e, a, ha⟩
    have := (h3 a).1 ha
    rw [← h1.1 e] at this
    exact (hr a).ne this
  · rintro ⟨⟨b, hb⟩, a, ha⟩
    have e2 := (h2 b).1 hb
    have e3 := (h3 a).1 ha
    have := ((hr a).trans_eq e2).trans (hs b)
    rw [e3] at this
    exact this.false
  · intro b b' hb hb'
    exact (typein_inj s).1 (((h2 b).1 hb).symm.trans ((h2 b').1 hb'))
  · intro a a' ha ha'
    exact (typein_inj r).1 (((h3 a).1 ha).trans ((h3 a').1 ha').symm)

end WellOrder

/-! ### Ordinals -/

/-- **Definition (Ordinal).** An ordinal is a transitive set `α` that is well-ordered by the
relation `∈`, in the strict sense: the relation `{(x, y) ∈ α × α : x ∈ y}` is a well-order of
`α`. -/
@[book "def:wo-ordinal"]
def IsOrdinalSet (x : ZFSet.{u}) : Prop :=
  IsTransitiveSet x ∧ IsWellOrderOn (Subrel (· ∈ ·) (· ∈ x))

/-- An ordinal of the book is an ordinal `ZFSet.IsOrdinal` of Mathlib. -/
theorem isOrdinalSet_iff (x : ZFSet.{u}) : IsOrdinalSet x ↔ x.IsOrdinal := by
  rw [IsOrdinalSet, isWellOrderOn_iff, isTransitiveSet_iff, isOrdinal_iff_isWellOrder]

/-- Two ordinals with isomorphic orders `∈` are equal. -/
theorem eq_of_relIso_ordinal {β α : ZFSet.{u}} (hβ : β.IsOrdinal) (hα : α.IsOrdinal)
    (f : Subrel (· ∈ ·) (· ∈ β) ≃r Subrel (· ∈ ·) (· ∈ α)) : β = α := by
  have key : ∀ x, ∀ hx : x ∈ β, (f ⟨x, hx⟩).1 = x := by
    intro x
    refine ZFSet.mem_wf.induction (C := fun x => ∀ hx : x ∈ β, (f ⟨x, hx⟩).1 = x) x ?_
    intro x ih hx
    refine ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · have hzα : z ∈ α := hα.mem_trans hz (f ⟨x, hx⟩).2
      have hfw : f (f.symm ⟨z, hzα⟩) = ⟨z, hzα⟩ := f.apply_symm_apply _
      have hwx : (f.symm ⟨z, hzα⟩).1 ∈ x := by
        have : Subrel (· ∈ ·) (· ∈ α) (f (f.symm ⟨z, hzα⟩)) (f ⟨x, hx⟩) := by
          rw [hfw]
          exact hz
        exact f.map_rel_iff.1 this
      have e1 : (f (f.symm ⟨z, hzα⟩)).1 = z := congrArg Subtype.val hfw
      have e2 : (f (f.symm ⟨z, hzα⟩)).1 = (f.symm ⟨z, hzα⟩).1 :=
        ih _ hwx (f.symm ⟨z, hzα⟩).2
      rw [← e1, e2]
      exact hwx
    · have hzβ : z ∈ β := hβ.mem_trans hz hx
      have h1 : (f ⟨z, hzβ⟩).1 ∈ (f ⟨x, hx⟩).1 := f.map_rel_iff.2 hz
      rwa [ih z hz hzβ] at h1
  refine ZFSet.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · have := (f ⟨x, hx⟩).2
    rwa [key x hx] at this
  · have e1 : (f (f.symm ⟨x, hx⟩)).1 = x := congrArg Subtype.val (f.apply_symm_apply _)
    have e2 : (f (f.symm ⟨x, hx⟩)).1 = (f.symm ⟨x, hx⟩).1 := key _ (f.symm ⟨x, hx⟩).2
    rw [← e1, e2]
    exact (f.symm ⟨x, hx⟩).2

/-- **Proposition (Elements of ordinals).** Let `α` be an ordinal.

1. Each element `β` of `α` is an ordinal, and `β = α_β`, the segment of `α` below `β`.
2. If `β` is an ordinal and `β ≅ α`, then `β = α`. -/
@[book "prop:wo-ordinal-elements"]
theorem ordinal_elements {α : ZFSet.{u}} (hα : α.IsOrdinal) :
    (∀ β ∈ α, β.IsOrdinal ∧ β = ZFSet.sep (· ∈ β) α) ∧
      ∀ β : ZFSet.{u}, β.IsOrdinal →
        Nonempty (Subrel (· ∈ ·) (· ∈ β) ≃r Subrel (· ∈ ·) (· ∈ α)) → β = α := by
  refine ⟨fun β hβ => ⟨hα.mem hβ, ZFSet.ext fun z => ?_⟩, fun β hβ ⟨f⟩ =>
    eq_of_relIso_ordinal hβ hα f⟩
  rw [mem_sep]
  exact ⟨fun hz => ⟨hα.mem_trans hz hβ, hz⟩, fun h => h.2⟩

/-- **Proposition (Ordinals are linearly ordered).** For ordinals `α` and `β`, exactly one of
`α ∈ β`, `α = β` and `β ∈ α` holds. Moreover `α ∈ β` holds exactly when `α ⊊ β`. -/
@[book "prop:wo-ordinal-trichotomy"]
theorem ordinal_trichotomy {α β : ZFSet.{u}} (hα : α.IsOrdinal) (hβ : β.IsOrdinal) :
    (α ∈ β ∨ α = β ∨ β ∈ α) ∧ ¬(α ∈ β ∧ α = β) ∧ ¬(α ∈ β ∧ β ∈ α) ∧ ¬(α = β ∧ β ∈ α) ∧
      (α ∈ β ↔ α ⊆ β ∧ α ≠ β) := by
  refine ⟨hα.mem_trichotomous hβ, ?_, fun h => mem_asymm h.1 h.2, ?_, ⟨fun h => ⟨hβ.subset_of_mem h,
    fun e => ?_⟩, fun h => ((hα.subset_iff_eq_or_mem hβ).1 h.1).resolve_left h.2⟩⟩
  · rintro ⟨h, rfl⟩
    exact mem_irrefl _ h
  · rintro ⟨rfl, h⟩
    exact mem_irrefl _ h
  · rw [e] at h
    exact mem_irrefl _ h

/-- **Proposition (Sets of ordinals).**

1. Each nonempty set `S` of ordinals has a least element, namely `⋂ S`.
2. A transitive set of ordinals is an ordinal.
3. For each set `S` of ordinals, `⋃ S` is an ordinal, and it is the least upper bound of `S`: the
   least ordinal `γ` with `α ≤ γ` for each `α ∈ S`.

In Lean: for ordinals, `α ≤ γ` is `α ⊆ γ` (`ZFSet.IsOrdinal.subset_iff_eq_or_mem`). -/
@[book "prop:wo-sup"]
theorem ordinal_sup :
    (∀ S : ZFSet.{u}, S.Nonempty → (∀ α ∈ S, α.IsOrdinal) → ⋂₀ S ∈ S ∧ ∀ β ∈ S, ⋂₀ S ⊆ β) ∧
      (∀ x : ZFSet.{u}, x.IsTransitive → (∀ α ∈ x, α.IsOrdinal) → x.IsOrdinal) ∧
      ∀ S : ZFSet.{u}, (∀ α ∈ S, α.IsOrdinal) → (⋃₀ S).IsOrdinal ∧ (∀ α ∈ S, α ⊆ ⋃₀ S) ∧
        ∀ γ : ZFSet.{u}, γ.IsOrdinal → (∀ α ∈ S, α ⊆ γ) → ⋃₀ S ⊆ γ := by
  have h2 : ∀ x : ZFSet.{u}, x.IsTransitive → (∀ α ∈ x, α.IsOrdinal) → x.IsOrdinal :=
    fun x hx h => isOrdinal_iff_forall_mem_isOrdinal.2 ⟨hx, h⟩
  refine ⟨fun S hS hord => ?_, h2, fun S hord => ⟨?_, fun α hα z hz => mem_sUnion_of_mem hz hα,
    fun γ _ h z hz => ?_⟩⟩
  · have hne : S ≠ ∅ := by
      rintro rfl
      obtain ⟨y, hy⟩ := (nonempty_def _).1 hS
      exact notMem_empty y hy
    obtain ⟨m, hm, hmS⟩ := regularity S hne
    have hsub : ∀ β ∈ S, m ⊆ β := by
      intro β hβ
      refine ((hord β hβ).notMem_iff_subset (hord m hm)).1 fun hβm => ?_
      have : β ∈ S ∩ m := mem_inter.2 ⟨hβ, hβm⟩
      rw [hmS] at this
      exact notMem_empty β this
    have heq : ⋂₀ S = m := by
      refine ZFSet.ext fun z => ?_
      rw [mem_sInter hS]
      exact ⟨fun h => h m hm, fun hz β hβ => hsub β hβ hz⟩
    rw [heq]
    exact ⟨hm, hsub⟩
  · refine h2 _ (IsTransitive.sUnion' fun y hy => (hord y hy).isTransitive) fun α hα => ?_
    obtain ⟨β, hβ, hαβ⟩ := mem_sUnion.1 hα
    exact (hord β hβ).mem hαβ
  · obtain ⟨α, hα, hzα⟩ := mem_sUnion.1 hz
    exact h α hα hzα

/-- **Theorem (Each well-order is isomorphic to an ordinal).** Each well-ordered set `(W, <)` is
isomorphic to exactly one ordinal. The isomorphism is unique, and it maps each `a ∈ W` to the
ordinal that is isomorphic to `W_a`.

In Lean: the ordinal is `(type r).toZFSet`, the von Neumann ordinal of the order type of `r`. -/
@[book "thm:wo-ordinal-type"]
theorem ordinal_type {α : Type u} (r : α → α → Prop) [IsWellOrder α r] :
    (∃! x : ZFSet.{u}, x.IsOrdinal ∧ Nonempty (r ≃r Subrel (· ∈ ·) (· ∈ x))) ∧
      ∃ e : r ≃r Subrel (· ∈ ·) (· ∈ (type r).toZFSet),
        (∀ f : r ≃r Subrel (· ∈ ·) (· ∈ (type r).toZFSet), f = e) ∧
        ∀ a, (e a).1.IsOrdinal ∧
          Nonempty (Subrel r (· ∈ segBelow r a) ≃r Subrel (· ∈ ·) (· ∈ (e a).1)) := by
  have hX := isOrdinal_toZFSet (type r)
  have : IsWellOrder _ (Subrel (· ∈ ·) (· ∈ (type r).toZFSet)) := hX.isWellOrder
  let g : r ↪r Subrel (· ∈ ·) (· ∈ (type r).toZFSet) :=
    { toFun := fun a => ⟨(typein r a).toZFSet, mem_toZFSet_iff.2 ⟨_, typein_lt_type r a, rfl⟩⟩
      inj' := fun a b h => (typein_inj r).1 (toZFSet_injective (congrArg Subtype.val h))
      map_rel_iff' := fun {a b} => by
        change (typein r a).toZFSet ∈ (typein r b).toZFSet ↔ r a b
        rw [toZFSet_mem_toZFSet_iff, typein_lt_typein] }
  have hg : Function.Surjective g := by
    rintro ⟨z, hz⟩
    obtain ⟨o, ho, rfl⟩ := mem_toZFSet_iff.1 hz
    obtain ⟨a, rfl⟩ := typein_surj r ho
    exact ⟨a, rfl⟩
  let e := RelIso.ofSurjective g hg
  refine ⟨⟨(type r).toZFSet, ⟨hX, ⟨e⟩⟩, fun x ⟨hx, ⟨f⟩⟩ => ?_⟩, e,
    fun f => (iso_unique r (Subrel (· ∈ ·) (· ∈ (type r).toZFSet))).1 f e,
    fun a => ⟨hX.mem (e a).2, ?_⟩⟩
  · exact eq_of_relIso_ordinal hx hX (f.symm.trans e)
  · let h : Subrel r (· ∈ segBelow r a) ↪r Subrel (· ∈ ·) (· ∈ (e a).1) :=
      { toFun := fun x => ⟨(e x.1).1, e.map_rel_iff.2 x.2⟩
        inj' := fun x y hxy => by
          have h1 := congrArg Subtype.val hxy
          exact Subtype.ext (e.injective (Subtype.ext h1))
        map_rel_iff' := fun {x y} => e.map_rel_iff }
    refine ⟨RelIso.ofSurjective h fun z => ?_⟩
    have hz' : z.1 ∈ (type r).toZFSet := hX.mem_trans z.2 (e a).2
    have hx : e (e.symm ⟨z.1, hz'⟩) = ⟨z.1, hz'⟩ := e.apply_symm_apply _
    have hra : r (e.symm ⟨z.1, hz'⟩) a := by
      refine e.map_rel_iff.1 ?_
      change (e (e.symm ⟨z.1, hz'⟩)).1 ∈ (e a).1
      rw [hx]
      exact z.2
    have h2 := congrArg Subtype.val hx
    exact ⟨⟨_, hra⟩, Subtype.ext h2⟩

/-- **Definition (Order type).** The order type of a well-ordered set `W` is the unique ordinal
isomorphic to `W`. We write it `type(W)`.

In Lean: the von Neumann ordinal of the order type `Ordinal.type r` of Mathlib. -/
@[book "def:wo-order-type"]
noncomputable def orderType {α : Type u} (r : α → α → Prop) [IsWellOrder α r] : ZFSet.{u} :=
  (type r).toZFSet

theorem orderType_spec {α : Type u} (r : α → α → Prop) [IsWellOrder α r] :
    (orderType r).IsOrdinal ∧ Nonempty (r ≃r Subrel (· ∈ ·) (· ∈ orderType r)) := by
  obtain ⟨e, -⟩ := (ordinal_type r).2
  exact ⟨isOrdinal_toZFSet _, ⟨e⟩⟩

/-! ### Successor and limit ordinals -/

/-- **Definition (Successor ordinal).** The successor of an ordinal `α` is `α + 1 = α ∪ {α}`. An
ordinal `β` is a successor ordinal if `β = α + 1` for some ordinal `α`.

In Lean: `α + 1` is `succ α` of Chapter 2. -/
@[book "def:wo-successor"]
def IsSuccessorOrdinal (β : ZFSet.{u}) : Prop :=
  ∃ α : ZFSet.{u}, α.IsOrdinal ∧ β = succ α

/-- **Proposition (The successor is the next ordinal).** For each ordinal `α`, the set `α + 1` is an
ordinal, `α < α + 1`, and there is no ordinal `β` with `α < β < α + 1`. -/
@[book "prop:wo-successor-least"]
theorem successor_least {α : ZFSet.{u}} (hα : α.IsOrdinal) :
    (succ α).IsOrdinal ∧ α ∈ succ α ∧ ¬∃ β : ZFSet.{u}, β.IsOrdinal ∧ α ∈ β ∧ β ∈ succ α := by
  refine ⟨isOrdinal_succ hα, mem_succ.2 (Or.inr rfl), ?_⟩
  rintro ⟨β, -, hαβ, hβ⟩
  rcases mem_succ.1 hβ with hβα | rfl
  · exact mem_asymm hαβ hβα
  · exact mem_irrefl _ hαβ

/-- **Definition (Limit ordinal).** A limit ordinal is an ordinal that is neither `0` nor a
successor ordinal. -/
@[book "def:wo-limit"]
def IsLimitOrdinal (α : ZFSet.{u}) : Prop :=
  α.IsOrdinal ∧ α ≠ ∅ ∧ ¬IsSuccessorOrdinal α

/-- **Proposition (Zero, successor or limit).** Each ordinal `α` is exactly one of: `0`, a successor
ordinal, a limit ordinal. Moreover:

1. `α` is a successor ordinal exactly when `α` has a greatest element `β`, and then `α = β + 1`;
2. `α` is a limit ordinal exactly when `α ≠ 0` and `α = sup α`, that is, for each `β < α` also
   `β + 1 < α`.

In Lean: `sup α` is `⋃ α`, and for ordinals `γ ≤ β` is `γ ⊆ β`. -/
@[book "prop:wo-three-kinds"]
theorem three_kinds {α : ZFSet.{u}} (hα : α.IsOrdinal) :
    (α = ∅ ∨ IsSuccessorOrdinal α ∨ IsLimitOrdinal α) ∧ ¬(α = ∅ ∧ IsSuccessorOrdinal α) ∧
      ¬(α = ∅ ∧ IsLimitOrdinal α) ∧ ¬(IsSuccessorOrdinal α ∧ IsLimitOrdinal α) ∧
      (IsSuccessorOrdinal α ↔ ∃ β ∈ α, ∀ γ ∈ α, γ ⊆ β) ∧
      (∀ β ∈ α, (∀ γ ∈ α, γ ⊆ β) → α = succ β) ∧
      (IsLimitOrdinal α ↔ α ≠ ∅ ∧ α = ⋃₀ α) ∧
      (IsLimitOrdinal α ↔ α ≠ ∅ ∧ ∀ β ∈ α, succ β ∈ α) := by
  have hgr : ∀ β ∈ α, (∀ γ ∈ α, γ ⊆ β) → α = succ β := by
    intro β hβ h
    refine ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · rcases ((hα.mem hz).subset_iff_eq_or_mem (hα.mem hβ)).1 (h z hz) with rfl | hzβ
      exacts [mem_succ.2 (Or.inr rfl), mem_succ.2 (Or.inl hzβ)]
    · rcases mem_succ.1 hz with hzβ | rfl
      exacts [hα.mem_trans hzβ hβ, hβ]
  have hlim : IsLimitOrdinal α ↔ α ≠ ∅ ∧ ∀ β ∈ α, succ β ∈ α := by
    constructor
    · rintro ⟨-, hne, hns⟩
      refine ⟨hne, fun β hβ => ?_⟩
      have hβo := hα.mem hβ
      rcases (isOrdinal_succ hβo).mem_trichotomous hα with h | h | h
      · exact h
      · exact absurd ⟨β, hβo, h.symm⟩ hns
      · rcases mem_succ.1 h with h | rfl
        · exact absurd h (mem_asymm hβ)
        · exact absurd hβ (mem_irrefl _)
    · rintro ⟨hne, h⟩
      refine ⟨hα, hne, ?_⟩
      rintro ⟨γ, -, rfl⟩
      exact mem_irrefl _ (h γ (mem_succ.2 (Or.inr rfl)))
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, fun ⟨β, hβ, h⟩ => ⟨β, hα.mem hβ, hgr β hβ h⟩⟩, hgr, ?_, hlim⟩
  · by_cases h0 : α = ∅
    · exact Or.inl h0
    by_cases hs : IsSuccessorOrdinal α
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr ⟨hα, h0, hs⟩)
  · rintro ⟨rfl, β, -, h⟩
    exact succ_ne_empty β h.symm
  · rintro ⟨h0, -, h0', -⟩
    exact h0' h0
  · rintro ⟨hs, -, -, hns⟩
    exact hns hs
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨β, mem_succ.2 (Or.inr rfl), fun γ hγ => ?_⟩
    rcases mem_succ.1 hγ with hγβ | rfl
    exacts [hβ.subset_of_mem hγβ, subset_rfl]
  · rw [hlim]
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨hne, ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
      · exact mem_sUnion_of_mem (mem_succ.2 (Or.inr rfl)) (h z hz)
      · obtain ⟨γ, hγ, hzγ⟩ := mem_sUnion.1 hz
        exact hα.mem_trans hzγ hγ
    · rintro ⟨hne, h⟩
      refine ⟨hne, fun β hβ => ?_⟩
      rw [h] at hβ
      obtain ⟨γ, hγ, hβγ⟩ := mem_sUnion.1 hβ
      have hγo := hα.mem hγ
      have hβo := hγo.mem hβγ
      have hsub : succ β ⊆ γ := by
        intro z hz
        rcases mem_succ.1 hz with hzβ | rfl
        exacts [hγo.mem_trans hzβ hβγ, hβγ]
      rcases ((isOrdinal_succ hβo).subset_iff_eq_or_mem hγo).1 hsub with e | hm
      · have e' : succ β = γ := e
        rw [e']
        exact hγ
      · exact hα.mem_trans hm hγ

/-! ### Burali-Forti -/

/-- **Theorem (Burali-Forti).** There is no set whose elements are exactly the ordinals. More
strongly, no set contains all the ordinals. -/
@[book "thm:wo-burali-forti"]
theorem burali_forti :
    IsProperClass (fun x : ZFSet.{u} => x.IsOrdinal) ∧
      ¬∃ S : ZFSet.{u}, ∀ x : ZFSet.{u}, x.IsOrdinal → x ∈ S := by
  have h2 : ¬∃ S : ZFSet.{u}, ∀ x : ZFSet.{u}, x.IsOrdinal → x ∈ S := by
    rintro ⟨S, hS⟩
    let T := ZFSet.sep (fun x => x.IsOrdinal) S
    have hT : T.IsOrdinal := by
      refine ordinal_sup.2.1 T (fun y hy z hz => ?_) fun α hα => (mem_sep.1 hα).2
      have hz := (mem_sep.1 hy).2.mem hz
      exact mem_sep.2 ⟨hS z hz, hz⟩
    have : T ∈ T := mem_sep.2 ⟨hS T hT, hT⟩
    exact mem_irrefl _ this
  exact ⟨fun ⟨c, hc⟩ => h2 ⟨c, fun x hx => (hc x).2 hx⟩, h2⟩

/-- **Proposition (Sets of ordinals are bounded).** A class of ordinals is a set exactly when it has
an upper bound among the ordinals.

In Lean: a class is a predicate `C`, and for ordinals `x ≤ γ` is `x ⊆ γ`. -/
@[book "prop:wo-bounded"]
theorem isSetClass_iff_bounded (C : ZFSet.{u} → Prop) (hC : ∀ x, C x → x.IsOrdinal) :
    IsSetClass C ↔ ∃ γ : ZFSet.{u}, γ.IsOrdinal ∧ ∀ x, C x → x ⊆ γ := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨hU, hle, -⟩ := ordinal_sup.2.2 c fun α hα => hC α ((hc α).1 hα)
    exact ⟨⋃₀ c, hU, fun x hx => hle x ((hc x).2 hx)⟩
  · rintro ⟨γ, -, h⟩
    refine ⟨ZFSet.sep C (powerset γ), fun x => ?_⟩
    rw [mem_sep, mem_powerset]
    exact ⟨fun hx => hx.2, fun hx => ⟨h x hx, hx⟩⟩

/-! ### Countable orders -/

/-- **Theorem (Countable orders embed in ℚ).** Let `(A, <)` be a countable linear order. Then there
is an increasing map `f : A → ℚ`. Its image is a subset of `ℚ` isomorphic to `A`. In particular,
each countable ordinal is the order type of a well-ordered subset of `ℚ`, and even of `ℚ ∩ (0, 1)`.

In Lean: a countable ordinal is an ordinal `o` with `card o ≤ ℵ₀`. -/
@[book "thm:wo-countable-in-q"]
theorem countable_embeds_in_rat :
    (∀ (A : Type u) [LinearOrder A] [Countable A],
      ∃ f : A → ℚ, StrictMono f ∧ Nonempty (A ≃o Set.range f)) ∧
      ∀ o : Ordinal.{0}, o.card ≤ Cardinal.aleph0 →
        ∃ S : Set ℚ, S ⊆ Set.Ioo 0 1 ∧ ∃ _ : IsWellOrder S (· < ·), type (α := S) (· < ·) = o := by
  refine ⟨fun A _ _ => ?_, fun o ho => ?_⟩
  · obtain ⟨e⟩ := Order.embedding_from_countable_to_dense A ℚ
    exact ⟨e, e.strictMono, ⟨e.strictMono.orderIso⟩⟩
  · have : Countable o.ToType := Cardinal.mk_le_aleph0_iff.1 (by rw [Cardinal.mk_toType]; exact ho)
    have : Nontrivial (Set.Ioo (0 : ℚ) 1) :=
      ⟨⟨⟨1 / 3, by norm_num, by norm_num⟩, ⟨2 / 3, by norm_num, by norm_num⟩, by
        intro h
        have := congrArg Subtype.val h
        norm_num at this⟩⟩
    obtain ⟨e⟩ := Order.embedding_from_countable_to_dense o.ToType (Set.Ioo (0 : ℚ) 1)
    let g : o.ToType → ℚ := fun x => (e x).1
    have hg : StrictMono g := fun x y h => e.strictMono h
    let iso := hg.orderIso
    have hwo : IsWellOrder (Set.range g) (· < ·) :=
      iso.symm.toRelIsoLT.toRelEmbedding.isWellOrder
    refine ⟨Set.range g, ?_, hwo, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact (e x).2
    · exact (type_eq.2 ⟨iso.symm.toRelIsoLT⟩).trans (type_toType o)

end Math3.F3
