/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch07BackForth
import Math3.F8.Ch07Saturated
import Mathlib.ModelTheory.Order
import Mathlib.Order.CountableDenseLinearOrder

/-!
# F8 Chapter 7: dense linear orders

The theory of dense linear orders without endpoints eliminates quantifiers, so the order of a tuple
decides its type. Later modules use this for the types over a set in a dense order.

Mathlib writes the language of orders with the relation `≤`. The formula `x < y` of the book is
then short for `x ≤ y ∧ ¬ y ≤ x`.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language Cardinal

universe u v w w' w₁ w₂

/-! ### From quantifier-free types to types -/

/-- In a theory that eliminates quantifiers the quantifier-free type of a tuple with any index type
decides its type. -/
theorem mtyp_same_of_qf {L : Language.{u, v}} {T : L.Theory} (h : QelmEliminates T) {M : Type w}
    {N : Type w'} [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    {α : Type w₁} {a : α → M} {b : α → N} (hab : MtypSameQF L a b) : MtypSame L a b := by
  classical
  intro φ
  let e := Fintype.equivFin φ.freeVarFinset
  let ψ : L.Formula (Fin (Fintype.card φ.freeVarFinset)) := φ.restrictFreeVar e
  let g : Fin (Fintype.card φ.freeVarFinset) → α := fun i => (e.symm i : α)
  have hg : ∀ x : φ.freeVarFinset, g (e x) = x := fun x =>
    congrArg Subtype.val (e.symm_apply_apply x)
  have h1 : ψ.Realize (a ∘ g) ↔ φ.Realize a :=
    BoundedFormula.realize_restrictFreeVar _ fun x => congrArg a (hg x)
  have h2 : ψ.Realize (b ∘ g) ↔ φ.Realize b :=
    BoundedFormula.realize_restrictFreeVar _ fun x => congrArg b (hg x)
  obtain ⟨θ, hθ, he⟩ := h _ ψ
  exact h1.symm.trans ((qelm_realize_iff he M _).trans ((hab.comp g θ hθ).trans
    ((qelm_realize_iff he N _).symm.trans h2)))

/-! ### Quantifier-free formulas about an order -/

section Order

variable {M : Type w} [LinearOrder M] [Language.order.Structure M]
  [Language.order.OrderedStructure M] {N : Type w'} [LinearOrder N] [Language.order.Structure N]
  [Language.order.OrderedStructure N] {α : Type w₁}

theorem mtyp_order_term {β : Type w₂} (t : Language.order.Term β) : ∃ i, t = Term.var i := by
  cases t with
  | var i => exact ⟨i, rfl⟩
  | func f ts => exact isEmptyElim f

/-- The order of a tuple decides its quantifier-free type. -/
theorem mtyp_order_qf {n : ℕ} {φ : Language.order.BoundedFormula α n}
    (hφ : BoundedFormula.IsQF φ) {a : α → M} {x : Fin n → M} {b : α → N} {y : Fin n → N}
    (h : ∀ i j, Sum.elim a x i ≤ Sum.elim a x j ↔ Sum.elim b y i ≤ Sum.elim b y j) :
    φ.Realize a x ↔ φ.Realize b y := by
  induction hφ with
  | falsum => exact Iff.rfl
  | of_isAtomic hat =>
    cases hat with
    | equal t₁ t₂ =>
      obtain ⟨i, rfl⟩ := mtyp_order_term t₁
      obtain ⟨j, rfl⟩ := mtyp_order_term t₂
      change Sum.elim a x i = Sum.elim a x j ↔ Sum.elim b y i = Sum.elim b y j
      rw [le_antisymm_iff, le_antisymm_iff, h, h]
    | rel R ts =>
      cases R
      obtain ⟨i, hi⟩ := mtyp_order_term (ts 0)
      obtain ⟨j, hj⟩ := mtyp_order_term (ts 1)
      have h1 := OrderedStructure.relMap_leSymb (L := Language.order)
        (fun k => (ts k).realize (Sum.elim a x))
      have h2 := OrderedStructure.relMap_leSymb (L := Language.order)
        (fun k => (ts k).realize (Sum.elim b y))
      rw [hi, hj] at h1 h2
      exact h1.trans ((h i j).trans h2.symm)
  | imp _ _ ih₁ ih₂ =>
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp]
    exact imp_congr ih₁ ih₂

theorem mtyp_order_sameQF {a : α → M} {b : α → N} (h : ∀ i j, a i ≤ a j ↔ b i ≤ b j) :
    MtypSameQF Language.order a b := by
  intro θ hθ
  refine mtyp_order_qf hθ fun i j => ?_
  rcases i with i | i
  · rcases j with j | j
    · exact h i j
    · exact j.elim0
  · exact i.elim0

/-- Two tuples with the same type have the same order. -/
theorem MtypSameQF.order {a : α → M} {b : α → N} (h : MtypSameQF Language.order a b) (i j : α) :
    a i ≤ a j ↔ b i ≤ b j := by
  have h1 := h ((leSymb : Language.order.Relations 2).formula₂ (Term.var i) (Term.var j))
    (BoundedFormula.IsAtomic.rel _ _).isQF
  rw [Formula.realize_rel₂, Formula.realize_rel₂, OrderedStructure.relMap_leSymb,
    OrderedStructure.relMap_leSymb] at h1
  exact h1

end Order

/-! ### One more element -/

section Partner

variable {M : Type w} [LinearOrder M] {N : Type w'} [LinearOrder N] {α : Type w₁}

/-- In a dense linear order without endpoints an element has a partner over a finite tuple. -/
theorem mtyp_order_partner [DenselyOrdered N] [NoMinOrder N] [NoMaxOrder N] [Nonempty N]
    [Finite α] {a : α → M} {b : α → N} (h : ∀ i j, a i ≤ a j ↔ b i ≤ b j) (c : M) :
    ∃ d : N, ∀ i, (a i ≤ c ↔ b i ≤ d) ∧ (c ≤ a i ↔ d ≤ b i) := by
  classical
  by_cases hc : ∃ j, a j = c
  · obtain ⟨j, rfl⟩ := hc
    exact ⟨b j, fun i => ⟨h i j, h j i⟩⟩
  · push Not at hc
    have := Fintype.ofFinite α
    obtain ⟨d, h1, h2⟩ := Order.exists_between_finsets
      ((Finset.univ.filter fun i => a i < c).image b)
      ((Finset.univ.filter fun i => c < a i).image b) (by
        intro x hx y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
        have h3 : a i < a j := (Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2
        exact lt_of_not_ge fun h4 => absurd ((h j i).2 h4) (not_le_of_gt h3))
    refine ⟨d, fun i => ?_⟩
    rcases lt_or_gt_of_ne (hc i) with hi | hi
    · have h3 : b i < d := h1 _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
      exact ⟨iff_of_true hi.le h3.le, iff_of_false (not_le_of_gt hi) (not_le_of_gt h3)⟩
    · have h3 : d < b i := h2 _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
      exact ⟨iff_of_false (not_le_of_gt hi) (not_le_of_gt h3), iff_of_true hi.le h3.le⟩

/-- A tuple whose entries are old ones or the new one has the same order as its partner. -/
theorem mtyp_order_cases {β : Type w₂} {a : α → M} {b : α → N} {c : M} {d : N}
    (h : ∀ i j, a i ≤ a j ↔ b i ≤ b j) (hd : ∀ i, (a i ≤ c ↔ b i ≤ d) ∧ (c ≤ a i ↔ d ≤ b i))
    {x : β → M} {y : β → N}
    (hβ : ∀ k, (∃ i, x k = a i ∧ y k = b i) ∨ (x k = c ∧ y k = d)) (k l : β) :
    x k ≤ x l ↔ y k ≤ y l := by
  rcases hβ k with ⟨i, h1, h2⟩ | ⟨h1, h2⟩
  · rcases hβ l with ⟨j, h3, h4⟩ | ⟨h3, h4⟩
    · rw [h1, h2, h3, h4]; exact h i j
    · rw [h1, h2, h3, h4]; exact (hd i).1
  · rcases hβ l with ⟨j, h3, h4⟩ | ⟨h3, h4⟩
    · rw [h1, h2, h3, h4]; exact (hd j).2
    · rw [h1, h2, h3, h4]; exact iff_of_true le_rfl le_rfl

end Partner

/-! ### Elimination for dense orders -/

/-- A model of the theory of dense linear orders without endpoints is one. -/
theorem mtyp_dlo_order (N : Type w) [Language.order.Structure N] [N ⊨ Language.order.dlo] :
    ∃ _ : LinearOrder N, Language.order.OrderedStructure N ∧ DenselyOrdered N ∧ NoMinOrder N ∧
      NoMaxOrder N := by
  classical
  let := Language.order.linearOrderOfModels N
  have := Language.order.denselyOrdered_of_dlo N
  have := Language.order.noBotOrder_of_dlo N
  have := Language.order.noTopOrder_of_dlo N
  exact ⟨inferInstance, inferInstance, inferInstance, NoBotOrder.to_noMinOrder N,
    NoTopOrder.to_noMaxOrder N⟩

theorem mtyp_dlo_elimination : QelmEliminates Language.order.dlo := by
  refine mtyp_back_and_forth _ fun M N _ _ _ _ _ _ _ _ n a b hab c => ?_
  obtain ⟨_, _, _, _, _⟩ := mtyp_dlo_order M
  obtain ⟨_, _, _, _, _⟩ := mtyp_dlo_order N
  obtain ⟨d, hd⟩ := mtyp_order_partner hab.order c
  refine ⟨d, mtyp_order_sameQF (mtyp_order_cases hab.order hd fun k => ?_)⟩
  refine Fin.lastCases (Or.inr ?_) (fun i => Or.inl ⟨i, ?_⟩) k
  · exact ⟨Fin.snoc_last _ _, Fin.snoc_last _ _⟩
  · exact ⟨Fin.snoc_castSucc _ _ _, Fin.snoc_castSucc _ _ _⟩

/-- In dense linear orders without endpoints the order of a tuple decides its type. -/
theorem mtyp_dlo_same {M : Type w} [LinearOrder M] [Language.order.Structure M]
    [Language.order.OrderedStructure M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M]
    [Nonempty M] {N : Type w'} [LinearOrder N] [Language.order.Structure N]
    [Language.order.OrderedStructure N] [DenselyOrdered N] [NoMinOrder N] [NoMaxOrder N]
    [Nonempty N] {α : Type w₁} {a : α → M} {b : α → N} (h : ∀ i j, a i ≤ a j ↔ b i ≤ b j) :
    MtypSame Language.order a b :=
  mtyp_same_of_qf mtyp_dlo_elimination (mtyp_order_sameQF h)

end Math3.F8
