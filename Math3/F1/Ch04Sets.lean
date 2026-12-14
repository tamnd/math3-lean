/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.Disjoint
import Math3.Core

/-!
# F1 Chapter 4: Sets

This module states and proves the results of Chapter 4 of the volume F1.

* A set of objects of a type `α` is a Mathlib `Set α`, and `x ∈ A` says that `x` is an element of
  `A`. The definitions of the book (the empty set, subsets, union, intersection, difference,
  complement, the union and the intersection of a family, the power set and the Cartesian
  product) are given by their elements, and each one is proved equal to the Mathlib form.
* The complement is taken in a universal set `U`, as in the book: `complIn U A` is `U \ A`. With
  `U = Set.univ` it is Mathlib's `Aᶜ`.
* The laws of union and intersection, the distributive laws and De Morgan's laws follow from
  their Mathlib forms or from the laws of logic, element by element.
* The two counts use Mathlib's finite sets `Finset α`: a set with `n` elements has `2 ^ n` subsets,
  and the product of sets with `m` and `n` elements has `m * n` elements.
* Russell's paradox is a fact of logic: for each relation `mem` on a type, no `R` has as its
  elements exactly the `x` with `¬ mem x x`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F1

variable {α β ι : Type*}

/-! ### Sets and elements -/

/-- A set is a collection of objects, taken together as one object. The objects in the
collection are the elements of the set. We write `x ∈ A` when `x` is an element of `A`.

In Lean: a set of objects of the type `α` is a Mathlib `Set α`, and `IsElement x A` is `x ∈ A`. -/
@[book "def:set"]
def IsElement (x : α) (A : Set α) : Prop :=
  x ∈ A

theorem isElement_iff (x : α) (A : Set α) : IsElement x A ↔ x ∈ A :=
  Iff.rfl

/-- The empty set is the set with no elements: `x ∉ ∅` for each object `x`. -/
@[book "def:sets-empty"]
def emptySet : Set α :=
  {_x | False}

theorem emptySet_eq : (emptySet : Set α) = ∅ :=
  rfl

theorem not_mem_emptySet (x : α) : x ∉ (emptySet : Set α) :=
  fun h => h

/-! ### Subsets and equality -/

/-- The set `A` is a subset of `B`, written `A ⊆ B`, when each element of `A` is an element of
`B`. -/
@[book "def:subset"]
def IsSubset (A B : Set α) : Prop :=
  ∀ x, x ∈ A → x ∈ B

/-- The set `A` is a proper subset of `B` when `A ⊆ B` and `A ≠ B`. -/
@[book "def:subset"]
def IsProperSubset (A B : Set α) : Prop :=
  IsSubset A B ∧ A ≠ B

theorem isSubset_iff (A B : Set α) : IsSubset A B ↔ A ⊆ B :=
  Iff.rfl

theorem isProperSubset_iff (A B : Set α) : IsProperSubset A B ↔ A ⊂ B :=
  (Set.ssubset_iff_subset_ne).symm

/-- First facts on subsets, for sets `A`, `B` and `C`.

1. `∅ ⊆ A`.
2. `A ⊆ A`.
3. If `A ⊆ B` and `B ⊆ C`, then `A ⊆ C`. -/
@[book "prop:sets-subset-basics"]
theorem subset_basics (A B C : Set α) :
    ∅ ⊆ A ∧ A ⊆ A ∧ (A ⊆ B → B ⊆ C → A ⊆ C) :=
  ⟨Set.empty_subset A, subset_rfl, fun h h' => h.trans h'⟩

/-- For sets `A` and `B`, `A = B` if and only if `A ⊆ B` and `B ⊆ A`.

In Lean: Mathlib's `Set.Subset.antisymm_iff`. -/
@[book "prop:extensionality"]
theorem eq_iff_subset_subset (A B : Set α) : A = B ↔ A ⊆ B ∧ B ⊆ A :=
  Set.Subset.antisymm_iff

/-! ### Union, intersection, difference and complement -/

/-- The union of two sets `A` and `B` is the set of the objects that are in `A` or in `B`. -/
@[book "def:union"]
def union (A B : Set α) : Set α :=
  {x | x ∈ A ∨ x ∈ B}

theorem union_eq (A B : Set α) : union A B = A ∪ B :=
  rfl

/-- The intersection of two sets `A` and `B` is the set of the objects that are in both `A` and
`B`. -/
@[book "def:intersection"]
def inter (A B : Set α) : Set α :=
  {x | x ∈ A ∧ x ∈ B}

/-- Two sets are disjoint when they have no element in common, that is, when `A ∩ B = ∅`. -/
@[book "def:intersection"]
def AreDisjoint (A B : Set α) : Prop :=
  A ∩ B = ∅

theorem inter_eq (A B : Set α) : inter A B = A ∩ B :=
  rfl

theorem areDisjoint_iff (A B : Set α) : AreDisjoint A B ↔ Disjoint A B :=
  Set.disjoint_iff_inter_eq_empty.symm

/-- The difference of two sets `A` and `B` is the set of the elements of `A` that are not in
`B`. -/
@[book "def:set-difference"]
def diff (A B : Set α) : Set α :=
  {x | x ∈ A ∧ x ∉ B}

theorem diff_eq (A B : Set α) : diff A B = A \ B :=
  rfl

/-- Let `U` be a set, the universal set of the problem, and let `A ⊆ U`. The complement of `A` is
the set of the elements of `U` that are not in `A`: `Aᶜ = U \ A`.

In Lean: `complIn U A`. The definition does not need `A ⊆ U`. -/
@[book "def:complement"]
def complIn (U A : Set α) : Set α :=
  {x | x ∈ U ∧ x ∉ A}

theorem complIn_eq (U A : Set α) : complIn U A = U \ A :=
  rfl

/-- When the universal set is all of `α`, the complement is Mathlib's `Aᶜ`. -/
theorem complIn_univ (A : Set α) : complIn Set.univ A = Aᶜ := by
  ext x
  simp [complIn]

/-! ### The algebra of sets -/

/-- First laws of union and intersection, for sets `A`, `B` and `C`.

1. `A ∪ B = B ∪ A` and `A ∩ B = B ∩ A`;
2. `(A ∪ B) ∪ C = A ∪ (B ∪ C)` and `(A ∩ B) ∩ C = A ∩ (B ∩ C)`;
3. `A ∪ A = A` and `A ∩ A = A`;
4. `A ∪ ∅ = A` and `A ∩ ∅ = ∅`;
5. `A ∩ B ⊆ A ⊆ A ∪ B`. -/
@[book "prop:sets-basic-laws"]
theorem basic_laws (A B C : Set α) :
    (A ∪ B = B ∪ A ∧ A ∩ B = B ∩ A) ∧
    ((A ∪ B) ∪ C = A ∪ (B ∪ C) ∧ (A ∩ B) ∩ C = A ∩ (B ∩ C)) ∧
    (A ∪ A = A ∧ A ∩ A = A) ∧
    (A ∪ ∅ = A ∧ A ∩ ∅ = ∅) ∧
    (A ∩ B ⊆ A ∧ A ⊆ A ∪ B) :=
  ⟨⟨Set.union_comm A B, Set.inter_comm A B⟩, ⟨Set.union_assoc A B C, Set.inter_assoc A B C⟩,
    ⟨Set.union_self A, Set.inter_self A⟩, ⟨Set.union_empty A, Set.inter_empty A⟩,
    ⟨Set.inter_subset_left, Set.subset_union_left⟩⟩

/-- The distributive laws: `A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)` and
`A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)`. -/
@[book "prop:distributive-sets"]
theorem distributive (A B C : Set α) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) ∧ A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) :=
  ⟨Set.inter_union_distrib_left A B C, Set.union_inter_distrib_left A B C⟩

/-- De Morgan's laws for sets: for subsets `A` and `B` of a universal set `U`,
`(A ∪ B)ᶜ = Aᶜ ∩ Bᶜ` and `(A ∩ B)ᶜ = Aᶜ ∪ Bᶜ`.

In Lean: the complements are taken in `U`. The laws hold for all sets `A` and `B`. -/
@[book "thm:de-morgan-sets"]
theorem de_morgan_sets (U A B : Set α) :
    complIn U (A ∪ B) = complIn U A ∩ complIn U B ∧
      complIn U (A ∩ B) = complIn U A ∪ complIn U B := by
  constructor <;> ext x <;> simp only [complIn, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    <;> tauto

/-- With `U = Set.univ`, these are Mathlib's `Set.compl_union` and `Set.compl_inter`. -/
theorem de_morgan_compl (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ ∧ (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ :=
  ⟨Set.compl_union A B, Set.compl_inter A B⟩

/-- For sets `A` and `B`, `A ⊆ B` if and only if `A ∩ B = A`.

In Lean: Mathlib's `Set.inter_eq_left`. -/
@[book "prop:sets-subset-intersection"]
theorem subset_iff_inter_eq (A B : Set α) : A ⊆ B ↔ A ∩ B = A :=
  Set.inter_eq_left.symm

/-! ### Indexed families -/

/-- The union of a family `(A i)` is the set of the `x` with `x ∈ A i` for some `i`.

In Lean: the index set is a type `ι`. -/
@[book "def:indexed-union"]
def familyUnion (A : ι → Set α) : Set α :=
  {x | ∃ i, x ∈ A i}

/-- The intersection of a family `(A i)` is the set of the `x` with `x ∈ A i` for all `i`. The
book requires a nonempty index set. -/
@[book "def:indexed-union"]
def familyInter (A : ι → Set α) : Set α :=
  {x | ∀ i, x ∈ A i}

theorem familyUnion_eq (A : ι → Set α) : familyUnion A = ⋃ i, A i := by
  ext x
  simp [familyUnion]

theorem familyInter_eq (A : ι → Set α) : familyInter A = ⋂ i, A i := by
  ext x
  simp [familyInter]

/-- De Morgan's laws for families: for a family `(A i)` of subsets of `U` with a nonempty index
set, the complement of the union is the intersection of the complements, and the complement of
the intersection is the union of the complements. -/
@[book "prop:sets-de-morgan-families"]
theorem de_morgan_families [Nonempty ι] (U : Set α) (A : ι → Set α) :
    complIn U (familyUnion A) = familyInter (fun i => complIn U (A i)) ∧
      complIn U (familyInter A) = familyUnion (fun i => complIn U (A i)) := by
  constructor
  · ext x
    simp only [complIn, familyUnion, familyInter, Set.mem_ofPred_eq, not_exists]
    constructor
    · rintro ⟨hU, h⟩ i
      exact ⟨hU, h i⟩
    · intro h
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨(h i).1, fun j => (h j).2⟩
  · ext x
    simp only [complIn, familyUnion, familyInter, Set.mem_ofPred_eq, not_forall]
    constructor
    · rintro ⟨hU, i, hi⟩
      exact ⟨i, hU, hi⟩
    · rintro ⟨i, hU, hi⟩
      exact ⟨hU, i, hi⟩

/-! ### Power sets and products -/

/-- The power set of a set `A` is the set of all subsets of `A`. -/
@[book "def:power-set"]
def powerSet (A : Set α) : Set (Set α) :=
  {S | S ⊆ A}

theorem powerSet_eq (A : Set α) : powerSet A = 𝒫 A :=
  rfl

/-- If a finite set `A` has `n` elements, then `𝒫(A)` has `2 ^ n` elements.

In Lean: Mathlib's `Finset.card_powerset`, for a finite set `s : Finset α`. -/
@[book "prop:sets-power-set-size"]
theorem card_powerset (s : Finset α) : s.powerset.card = 2 ^ s.card :=
  Finset.card_powerset s

/-- An ordered pair `(a, b)` consists of a first entry `a` and a second entry `b`.

In Lean: the ordered pairs with entries in `α` and `β` are the type `α × β`. -/
@[book "def:sets-ordered-pair"]
abbrev OrderedPair (α β : Type*) :=
  α × β

/-- Two ordered pairs are equal when their first entries are equal and their second entries are
equal. -/
theorem orderedPair_eq_iff (a c : α) (b d : β) :
    ((a, b) : OrderedPair α β) = (c, d) ↔ a = c ∧ b = d :=
  by simp

/-- The Cartesian product of two sets `A` and `B` is the set of all ordered pairs with first
entry in `A` and second entry in `B`. -/
@[book "def:cartesian-product"]
def cartProd (A : Set α) (B : Set β) : Set (α × β) :=
  {p | p.1 ∈ A ∧ p.2 ∈ B}

theorem cartProd_eq (A : Set α) (B : Set β) : cartProd A B = A ×ˢ B :=
  rfl

/-- If `A` has `m` elements and `B` has `n` elements, then `A × B` has `m n` elements.

In Lean: Mathlib's `Finset.card_product`. -/
@[book "prop:sets-product-size"]
theorem card_product (s : Finset α) (t : Finset β) : (s ×ˢ t).card = s.card * t.card :=
  Finset.card_product s t

/-! ### Russell's paradox -/

/-- Russell's paradox: there is no set `R` such that, for each set `x`, `x ∈ R` if and only if
`x ∉ x`.

In Lean: the objects are the terms of a type `S`, and `mem x y` says that `x` is an element of
`y`. The proof uses only logic: put `x = R`. -/
@[book "thm:russell"]
theorem russell {S : Type*} (mem : S → S → Prop) : ¬∃ R, ∀ x, mem x R ↔ ¬mem x x := by
  rintro ⟨R, h⟩
  have hR := h R
  by_cases hm : mem R R
  · exact hR.mp hm hm
  · exact hm (hR.mpr hm)

end Math3.F1
