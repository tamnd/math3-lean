/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Rel
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Setoid.Partition
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Math3.F1.Ch05Functions

/-!
# F1 Chapter 6: Relations

This module states and proves the results of Chapter 6 of the volume F1.

* A relation from `A` to `B` is a subset of the Cartesian product `cartProd A B` of Chapter 4.
  On types it is a set of pairs `RelSet α β`, which is Mathlib's `SetRel α β`, and it is the
  same as a predicate `α → β → Prop`. From Section 2 on, a relation on `α` is given by its
  predicate `r : α → α → Prop`, with `r a b` for `a R b`, as in Mathlib.
* The properties of relations (reflexive, symmetric, antisymmetric, transitive), equivalence
  relations, partial and total orders are defined in the words of the book, and each one is
  proved equal to the Mathlib form (`Std.Refl`, `Std.Symm`, `Std.Antisymm`, `IsTrans`,
  `Equivalence`, `IsPartialOrder`, `IsLinearOrder`).
* The equivalence class `relClass r a` and the quotient set `relQuotient r` are sets, as in the
  book. The quotient set is Mathlib's `Setoid.classes`, and a partition `RelPartition P` is
  Mathlib's `Setoid.IsPartition`. Equivalence relations and partitions correspond.
* A set with three elements has five equivalence relations: the proof codes such a relation on
  `Fin 3` by three truth values.
* The integers are built as classes of pairs of natural numbers, with the addition of classes.
* Covers (the lines of a Hasse diagram), greatest, maximal, least and minimal elements, bounds and
  least upper bounds are defined for a relation, and agree with Mathlib's `CovBy`, `IsGreatest`,
  `Maximal`, `upperBounds` and `IsLUB` for the order `≤`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F1

variable {α β : Type*}

/-! ### Relations as sets of pairs -/

/-- Let `A` and `B` be sets. A relation from `A` to `B` is a subset `R` of the Cartesian product
`A × B`. A relation from `A` to `A` is a relation on `A`.

In Lean: `IsRelation A B R` says that `R ⊆ cartProd A B`, with the product of Chapter 4. -/
@[book "def:relation"]
def IsRelation (A : Set α) (B : Set β) (R : Set (α × β)) : Prop :=
  R ⊆ cartProd A B

/-- A relation from the type `α` to the type `β` is a set of pairs. It is Mathlib's
`SetRel α β`. -/
@[book "def:relation"]
abbrev RelSet (α β : Type*) :=
  Set (α × β)

/-- When `(a, b) ∈ R` we write `a R b` and say that `a` is related to `b`. -/
@[book "def:relation"]
def RelHolds (R : RelSet α β) (a : α) (b : β) : Prop :=
  (a, b) ∈ R

theorem relSet_eq (α β : Type*) : RelSet α β = SetRel α β :=
  rfl

/-- Each set of pairs is a relation from `Set.univ` to `Set.univ`. -/
theorem isRelation_univ (R : RelSet α β) : IsRelation Set.univ Set.univ R :=
  fun _ _ => ⟨trivial, trivial⟩

/-- The relation given by a condition `p`: the set of the pairs that satisfy `p`. -/
def relOfPred (p : α → β → Prop) : RelSet α β :=
  {x | p x.1 x.2}

/-- A relation and its condition `a R b` determine each other. -/
theorem relHolds_relOfPred (p : α → β → Prop) : RelHolds (relOfPred p) = p :=
  rfl

theorem relOfPred_relHolds (R : RelSet α β) : relOfPred (RelHolds R) = R := by
  ext ⟨a, b⟩
  rfl

/-! ### Properties of relations -/

/-- The relation `R` is reflexive if `a R a` for each `a ∈ A`.

In Lean: the relation on `α` is given by its predicate `r`, with `r a b` for `a R b`. -/
@[book "def:reflexive"]
def RelReflexive (r : α → α → Prop) : Prop :=
  ∀ a, r a a

/-- The relation `R` is symmetric if for all `a, b ∈ A`, `a R b` implies `b R a`. -/
@[book "def:rel-symmetric"]
def RelSymmetric (r : α → α → Prop) : Prop :=
  ∀ a b, r a b → r b a

/-- The relation `R` is antisymmetric if for all `a, b ∈ A`, `a R b` and `b R a` together imply
`a = b`. -/
@[book "def:antisymmetric"]
def RelAntisymmetric (r : α → α → Prop) : Prop :=
  ∀ a b, r a b → r b a → a = b

/-- The relation `R` is transitive if for all `a, b, c ∈ A`, `a R b` and `b R c` together imply
`a R c`. -/
@[book "def:transitive"]
def RelTransitive (r : α → α → Prop) : Prop :=
  ∀ a b c, r a b → r b c → r a c

theorem relReflexive_iff (r : α → α → Prop) : RelReflexive r ↔ Std.Refl r :=
  ⟨fun h => ⟨h⟩, fun h => h.1⟩

theorem relSymmetric_iff (r : α → α → Prop) : RelSymmetric r ↔ Std.Symm r :=
  ⟨fun h => ⟨h⟩, fun h => h.1⟩

theorem relAntisymmetric_iff (r : α → α → Prop) : RelAntisymmetric r ↔ Std.Antisymm r :=
  ⟨fun h => ⟨h⟩, fun h => h.1⟩

theorem relTransitive_iff (r : α → α → Prop) : RelTransitive r ↔ IsTrans α r :=
  ⟨fun h => ⟨h⟩, fun h => h.1⟩

/-! ### Equivalence relations and classes -/

/-- An equivalence relation on a set `A` is a relation on `A` that is reflexive, symmetric and
transitive. -/
@[book "def:equivalence-relation"]
def RelEquivalence (r : α → α → Prop) : Prop :=
  RelReflexive r ∧ RelSymmetric r ∧ RelTransitive r

theorem relEquivalence_iff (r : α → α → Prop) : RelEquivalence r ↔ Equivalence r :=
  ⟨fun h => ⟨h.1, fun hab => h.2.1 _ _ hab, fun hab hbc => h.2.2 _ _ _ hab hbc⟩,
    fun h => ⟨h.refl, fun _ _ => h.symm, fun _ _ _ => h.trans⟩⟩

/-- Let `∼` be an equivalence relation on a set `A`, and let `a ∈ A`. The equivalence class of
`a` is the set `[a] = {x ∈ A : x ∼ a}` of all the elements equivalent to `a`.

In Lean: the definition does not need that `r` is an equivalence relation. -/
@[book "def:equivalence-class"]
def relClass (r : α → α → Prop) (a : α) : Set α :=
  {x | r x a}

/-- Two classes are equal exactly when their elements are related. -/
theorem relClass_eq_iff {r : α → α → Prop} (h : RelEquivalence r) {a b : α} :
    relClass r a = relClass r b ↔ r a b := by
  obtain ⟨hrefl, hsymm, htrans⟩ := h
  constructor
  · intro hab
    have ha : a ∈ relClass r a := hrefl a
    rw [hab] at ha
    exact ha
  · intro hab
    ext x
    exact ⟨fun hx => htrans x a b hx hab, fun hx => htrans x b a hx (hsymm a b hab)⟩

/-- Classes are equal or disjoint. Let `∼` be an equivalence relation on `A` and let
`a, b ∈ A`.

1. `a ∈ [a]`.
2. `[a] = [b]` if and only if `a ∼ b`.
3. If `[a] ∩ [b] ≠ ∅`, then `[a] = [b]`. -/
@[book "prop:class-equal-or-disjoint"]
theorem rel_class_equal_or_disjoint {r : α → α → Prop} (h : RelEquivalence r) (a b : α) :
    a ∈ relClass r a ∧ (relClass r a = relClass r b ↔ r a b) ∧
      (relClass r a ∩ relClass r b ≠ ∅ → relClass r a = relClass r b) := by
  refine ⟨h.1 a, relClass_eq_iff h, fun hne => ?_⟩
  obtain ⟨x, hxa, hxb⟩ := Set.nonempty_iff_ne_empty.2 hne
  exact (relClass_eq_iff h).2 (h.2.2 a x b (h.2.1 x a hxa) hxb)

/-- Let `∼` be an equivalence relation on a set `A`. The quotient set of `A` by `∼` is the set
of the equivalence classes, `A/∼ = {[a] : a ∈ A}`. -/
@[book "def:quotient-set"]
def relQuotient (r : α → α → Prop) : Set (Set α) :=
  {S | ∃ a, S = relClass r a}

/-- The quotient set is the set `Setoid.classes` of the classes of Mathlib. -/
theorem relQuotient_eq_classes {r : α → α → Prop} (h : RelEquivalence r) :
    relQuotient r = Setoid.classes ⟨r, (relEquivalence_iff r).1 h⟩ :=
  rfl

/-! ### Partitions -/

/-- A partition of a set `A` is a set `P` of subsets of `A`, the blocks of the partition, such
that

1. each block is nonempty;
2. two different blocks are disjoint: if `S, T ∈ P` and `S ≠ T`, then `S ∩ T = ∅`;
3. the union of the blocks is `A`: each `a ∈ A` lies in some block.

In Lean: `A` is the type `α`, so each block is a subset of `A`. -/
@[book "def:partition"]
def RelPartition (P : Set (Set α)) : Prop :=
  (∀ S ∈ P, S.Nonempty) ∧ (∀ S ∈ P, ∀ T ∈ P, S ≠ T → S ∩ T = ∅) ∧ ∀ a, ∃ S ∈ P, a ∈ S

/-- A partition is a partition in the sense of Mathlib's `Setoid.IsPartition`. -/
theorem relPartition_iff (P : Set (Set α)) : RelPartition P ↔ Setoid.IsPartition P := by
  constructor
  · rintro ⟨hne, hdisj, hcov⟩
    refine ⟨fun h0 => ?_, fun a => ?_⟩
    · obtain ⟨x, hx⟩ := hne ∅ h0
      exact hx
    · obtain ⟨S, hS, haS⟩ := hcov a
      refine ⟨S, ⟨hS, haS⟩, fun T hT => ?_⟩
      by_contra hTS
      have ha : a ∈ T ∩ S := ⟨hT.2, haS⟩
      rw [hdisj T hT.1 S hS hTS] at ha
      exact ha
  · rintro ⟨h0, h⟩
    refine ⟨fun S hS => ?_, fun S hS T hT hST => ?_, fun a => ?_⟩
    · rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      exact h0 hS
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxS hxT
      obtain ⟨B, _, hB⟩ := h x
      exact hST ((hB S ⟨hS, hxS⟩).trans (hB T ⟨hT, hxT⟩).symm)
    · obtain ⟨B, hB, _⟩ := h a
      exact ⟨B, hB.1, hB.2⟩

/-- The relation of a set of blocks `P`: `a` and `b` lie in the same block of `P`. -/
def relSameBlock (P : Set (Set α)) (a b : α) : Prop :=
  ∃ S ∈ P, a ∈ S ∧ b ∈ S

/-- In a partition, the block of an element is unique. -/
theorem relPartition_block_eq {P : Set (Set α)} (hP : RelPartition P) {S T : Set α} (hS : S ∈ P)
    (hT : T ∈ P) {a : α} (haS : a ∈ S) (haT : a ∈ T) : S = T := by
  by_contra hST
  have ha : a ∈ S ∩ T := ⟨haS, haT⟩
  rw [hP.2.1 S hS T hT hST] at ha
  exact ha

/-- In a partition, the class of `a` for the relation "same block" is the block of `a`. -/
theorem relClass_relSameBlock {P : Set (Set α)} (hP : RelPartition P) {T : Set α} (hT : T ∈ P)
    {a : α} (ha : a ∈ T) : relClass (relSameBlock P) a = T := by
  ext x
  constructor
  · rintro ⟨S, hS, hxS, haS⟩
    rw [← relPartition_block_eq hP hS hT haS ha]
    exact hxS
  · intro hx
    exact ⟨T, hT, hx, ha⟩

theorem relEquivalence_relSameBlock {P : Set (Set α)} (hP : RelPartition P) :
    RelEquivalence (relSameBlock P) := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · obtain ⟨S, hS, ha⟩ := hP.2.2 a
    exact ⟨S, hS, ha, ha⟩
  · rintro a b ⟨S, hS, ha, hb⟩
    exact ⟨S, hS, hb, ha⟩
  · rintro a b c ⟨S, hS, ha, hb⟩ ⟨T, hT, hb', hc⟩
    refine ⟨S, hS, ha, ?_⟩
    rw [relPartition_block_eq hP hS hT hb hb']
    exact hc

theorem relQuotient_relSameBlock {P : Set (Set α)} (hP : RelPartition P) :
    relQuotient (relSameBlock P) = P := by
  ext S
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨T, hT, ha⟩ := hP.2.2 a
    rw [relClass_relSameBlock hP hT ha]
    exact hT
  · intro hS
    obtain ⟨a, ha⟩ := hP.1 S hS
    exact ⟨a, (relClass_relSameBlock hP hS ha).symm⟩

/-- The classes of an equivalence relation form a partition. -/
theorem relPartition_relQuotient {r : α → α → Prop} (h : RelEquivalence r) :
    RelPartition (relQuotient r) := by
  refine ⟨?_, ?_, fun a => ⟨relClass r a, ⟨a, rfl⟩, h.1 a⟩⟩
  · rintro S ⟨a, rfl⟩
    exact ⟨a, h.1 a⟩
  · rintro S ⟨a, rfl⟩ T ⟨b, rfl⟩ hne
    by_contra h'
    exact hne ((rel_class_equal_or_disjoint h a b).2.2 h')

theorem relSameBlock_relQuotient {r : α → α → Prop} (h : RelEquivalence r) :
    relSameBlock (relQuotient r) = r := by
  funext a b
  apply propext
  constructor
  · rintro ⟨S, ⟨c, rfl⟩, ha, hb⟩
    exact h.2.2 a c b ha (h.2.1 b c hb)
  · intro hab
    exact ⟨relClass r b, ⟨b, rfl⟩, hab, h.1 b⟩

/-- Equivalence relations and partitions. Let `A` be a set.

1. If `∼` is an equivalence relation on `A`, then the set of its equivalence classes is a
   partition of `A`.
2. If `P` is a partition of `A`, then the relation "`a` and `b` lie in the same block of `P`" is
   an equivalence relation on `A`, and its classes are the blocks of `P`.
3. The two constructions undo each other. If you start from `∼`, form the partition by part 1
   and then the relation by part 2, you get `∼` back. If you start from `P`, form the relation
   and then its classes, you get `P` back. -/
@[book "thm:equivalence-partition"]
theorem rel_equivalence_partition :
    (∀ r : α → α → Prop, RelEquivalence r → RelPartition (relQuotient r)) ∧
      (∀ P : Set (Set α), RelPartition P →
        RelEquivalence (relSameBlock P) ∧ relQuotient (relSameBlock P) = P) ∧
      (∀ r : α → α → Prop, RelEquivalence r → relSameBlock (relQuotient r) = r) ∧
      (∀ P : Set (Set α), RelPartition P → relQuotient (relSameBlock P) = P) :=
  ⟨fun _ h => relPartition_relQuotient h,
    fun _ hP => ⟨relEquivalence_relSameBlock hP, relQuotient_relSameBlock hP⟩,
    fun _ h => relSameBlock_relQuotient h, fun _ hP => relQuotient_relSameBlock hP⟩

/-! ### Five equivalence relations on three elements -/

/-- The relation on `Fin 3` with the code `t`: `t.1` says whether `0 ∼ 1`, `t.2.1` whether
`0 ∼ 2`, and `t.2.2` whether `1 ∼ 2`. Each element is related to itself. -/
def relOfCode (t : Bool × Bool × Bool) (a b : Fin 3) : Prop :=
  ![![true, t.1, t.2.1], ![t.1, true, t.2.2], ![t.2.1, t.2.2, true]] a b = true

/-- The codes of the five equivalence relations on `Fin 3`. -/
def relGoodCodes : Finset (Bool × Bool × Bool) :=
  {(false, false, false), (true, false, false), (false, true, false), (false, false, true),
    (true, true, true)}

open Classical in
/-- The code of a relation on `Fin 3`. -/
noncomputable def relCode (r : Fin 3 → Fin 3 → Prop) : Bool × Bool × Bool :=
  (decide (r 0 1), decide (r 0 2), decide (r 1 2))

theorem relEquivalence_relOfCode {t : Bool × Bool × Bool} (ht : t ∈ relGoodCodes) :
    RelEquivalence (relOfCode t) := by
  have key : ∀ t ∈ relGoodCodes, ∀ a b c : Fin 3,
      relOfCode t a a ∧ (relOfCode t a b → relOfCode t b a) ∧
        (relOfCode t a b → relOfCode t b c → relOfCode t a c) := by
    unfold relOfCode
    decide
  exact ⟨fun a => (key t ht a a a).1, fun a b => (key t ht a b a).2.1,
    fun a b c => (key t ht a b c).2.2⟩

theorem relCode_mem {r : Fin 3 → Fin 3 → Prop} (hr : RelEquivalence r) :
    relCode r ∈ relGoodCodes := by
  obtain ⟨_, hs, ht⟩ := hr
  unfold relCode
  by_cases h1 : r 0 1 <;> by_cases h2 : r 0 2 <;> by_cases h3 : r 1 2 <;>
    simp only [h1, h2, h3, decide_true, decide_false] <;> try decide
  all_goals exfalso
  all_goals first
    | exact h3 (ht 1 0 2 (hs 0 1 h1) h2)
    | exact h2 (ht 0 1 2 h1 h3)
    | exact h1 (ht 0 2 1 h2 (hs 1 2 h3))

theorem relOfCode_relCode {r : Fin 3 → Fin 3 → Prop} (hr : RelEquivalence r) :
    relOfCode (relCode r) = r := by
  obtain ⟨hr1, hs, _⟩ := hr
  have hrefl : ∀ a, r a a := hr1
  have hsymm : ∀ a b, r b a ↔ r a b := fun a b => ⟨hs b a, hs a b⟩
  funext a b
  apply propext
  fin_cases a <;> fin_cases b <;>
    simp [relOfCode, relCode, hrefl, hsymm 0 1, hsymm 0 2, hsymm 1 2]

theorem relCode_relOfCode (t : Bool × Bool × Bool) : relCode (relOfCode t) = t := by
  obtain ⟨x, y, z⟩ := t
  cases x <;> cases y <;> cases z <;> simp [relCode, relOfCode]

/-- The equivalence relations on `Fin 3` correspond to the five good codes. -/
noncomputable def relEquivCodes :
    {r : Fin 3 → Fin 3 → Prop // RelEquivalence r} ≃ {t // t ∈ relGoodCodes} where
  toFun r := ⟨relCode r.1, relCode_mem r.2⟩
  invFun t := ⟨relOfCode t.1, relEquivalence_relOfCode t.2⟩
  left_inv r := Subtype.ext (relOfCode_relCode r.2)
  right_inv t := Subtype.ext (relCode_relOfCode t.1)

theorem rel_count_equivalences_fin_three :
    Nat.card {r : Fin 3 → Fin 3 → Prop // RelEquivalence r} = 5 := by
  rw [Nat.card_congr relEquivCodes, Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

/-- A set of three elements has exactly five equivalence relations.

In Lean: the set is a finite type `α` with three elements. -/
@[book "cor:rel-count-equivalences"]
theorem rel_count_equivalences [Fintype α] (h : Fintype.card α = 3) :
    Nat.card {r : α → α → Prop // RelEquivalence r} = 5 := by
  have e : α ≃ Fin 3 := Fintype.equivFinOfCardEq h
  have key : ∀ r : α → α → Prop, RelEquivalence r ↔
      RelEquivalence (fun a b : Fin 3 => r (e.symm a) (e.symm b)) := by
    intro r
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun a => h1 (e.symm a), fun a b => h2 (e.symm a) (e.symm b),
        fun a b c => h3 (e.symm a) (e.symm b) (e.symm c)⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun a => ?_, fun a b hab => ?_, fun a b c hab hbc => ?_⟩
      · simpa using h1 (e a)
      · simpa using h2 (e a) (e b) (by simpa using hab)
      · simpa using h3 (e a) (e b) (e c) (by simpa using hab) (by simpa using hbc)
  rw [← rel_count_equivalences_fin_three]
  exact Nat.card_congr (Equiv.subtypeEquiv (e.arrowCongr (e.arrowCongr (Equiv.refl Prop))) key)

/-! ### Quotient sets -/

/-- The quotient map is the function `q : A → A/∼` with `q(a) = [a]`. -/
@[book "def:quotient-set"]
def relQuotientMap (r : α → α → Prop) (a : α) : relQuotient r :=
  ⟨relClass r a, a, rfl⟩

/-- For an equivalence relation, the quotient set is in bijection with Mathlib's `Quotient`. -/
noncomputable def relQuotientEquiv {r : α → α → Prop} (h : RelEquivalence r) :
    relQuotient r ≃ Quotient (⟨r, (relEquivalence_iff r).1 h⟩ : Setoid α) :=
  (Equiv.cast (congrArg Set.Elem (relQuotient_eq_classes h))).trans
    (Setoid.quotientEquivClasses _).symm

/-- A representative of a class, chosen from the class. -/
noncomputable def relRep {r : α → α → Prop} (x : relQuotient r) : α :=
  Classical.choose (show ∃ a, x.1 = relClass r a from x.2)

theorem relQuotientMap_relRep {r : α → α → Prop} (x : relQuotient r) :
    relQuotientMap r (relRep x) = x :=
  Subtype.ext (Classical.choose_spec (show ∃ a, x.1 = relClass r a from x.2)).symm

theorem relQuotientMap_eq_iff {r : α → α → Prop} (h : RelEquivalence r) {a b : α} :
    relQuotientMap r a = relQuotientMap r b ↔ r a b :=
  Subtype.ext_iff.trans (relClass_eq_iff h)

/-- Functions on a quotient set. Let `∼` be an equivalence relation on `A`, and let `g : A → B`
be a function such that `a ∼ a'` implies `g(a) = g(a')` for all `a, a' ∈ A`. Then there is
exactly one function `ḡ : A/∼ → B` with `ḡ([a]) = g(a)` for each `a ∈ A`. In other words,
`ḡ ∘ q = g`. -/
@[book "prop:well-defined-quotient-map"]
theorem rel_quotient_lift {r : α → α → Prop} (h : RelEquivalence r) (g : α → β)
    (hg : ∀ a a', r a a' → g a = g a') :
    ∃! gbar : relQuotient r → β, gbar ∘ relQuotientMap r = g := by
  refine ⟨fun x => g (relRep x), ?_, fun g' hg' => ?_⟩
  · funext a
    exact hg _ _ ((relQuotientMap_eq_iff h).1 (relQuotientMap_relRep _))
  · have hg'' : g' ∘ relQuotientMap r = g := hg'
    funext x
    show g' x = g (relRep x)
    rw [← congrFun hg'' (relRep x), Function.comp_apply, relQuotientMap_relRep]

/-! ### The integers from pairs -/

/-- On `ℕ × ℕ` let `(a, b) ∼ (c, d)` mean `a + d = b + c`. -/
@[book "def:int-pair"]
def intPairRel (p q : ℕ × ℕ) : Prop :=
  p.1 + q.2 = p.2 + q.1

/-- The integers are the elements of the quotient set `(ℕ × ℕ)/∼`. -/
@[book "def:int-pair"]
abbrev IntPairs : Set (Set (ℕ × ℕ)) :=
  relQuotient intPairRel

/-- The class `[(a, b)]`, which stands for the integer `a - b`. -/
def intPairClass (a b : ℕ) : IntPairs :=
  relQuotientMap intPairRel (a, b)

theorem intPairRel_equivalence : RelEquivalence intPairRel := by
  refine ⟨fun p => Nat.add_comm _ _, fun p q h => ?_, fun p q s h1 h2 => ?_⟩ <;>
    unfold intPairRel at * <;> omega

/-- Two pairs are related when they give the same integer. -/
theorem intPairRel_iff (p q : ℕ × ℕ) : intPairRel p q ↔ (p.1 : ℤ) - p.2 = q.1 - q.2 := by
  unfold intPairRel
  omega

/-- The sum of two classes, by the rule `[(a, b)] + [(c, d)] = [(a + c, b + d)]` applied to
chosen representatives. -/
noncomputable def intPairAdd (x y : IntPairs) : IntPairs :=
  relQuotientMap intPairRel ((relRep x).1 + (relRep y).1, (relRep x).2 + (relRep y).2)

theorem intPairAdd_intPairClass (a b c d : ℕ) :
    intPairAdd (intPairClass a b) (intPairClass c d) = intPairClass (a + c) (b + d) := by
  unfold intPairAdd intPairClass
  rw [relQuotientMap_eq_iff intPairRel_equivalence]
  have h1 := (relQuotientMap_eq_iff intPairRel_equivalence).1
    (relQuotientMap_relRep (relQuotientMap intPairRel (a, b)))
  have h2 := (relQuotientMap_eq_iff intPairRel_equivalence).1
    (relQuotientMap_relRep (relQuotientMap intPairRel (c, d)))
  unfold intPairRel at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  omega

/-- The integers from pairs. Let `∼` be the relation `(a, b) ∼ (c, d)` when `a + d = b + c`.

1. Each class contains exactly one pair of the form `(m, 0)` or `(0, m)` with `m ∈ ℕ`, where
   `(0, 0)` counts once.
2. The rule `[(a, b)] + [(c, d)] = [(a + c, b + d)]` is well defined.
3. The map `ℕ → (ℕ × ℕ)/∼`, `m ↦ [(m, 0)]`, is injective and keeps addition:
   `[(m, 0)] + [(k, 0)] = [(m + k, 0)]`.

In Lean: the addition `intPairAdd` adds chosen representatives, and part 2 says that the result
is the class given by the rule for any representatives. -/
@[book "prop:int-from-pairs"]
theorem int_from_pairs :
    (∀ p : ℕ × ℕ, ∃! q : ℕ × ℕ, q ∈ relClass intPairRel p ∧ (q.2 = 0 ∨ q.1 = 0)) ∧
      (∀ a b c d : ℕ,
        intPairAdd (intPairClass a b) (intPairClass c d) = intPairClass (a + c) (b + d)) ∧
      Function.Injective (fun m : ℕ => intPairClass m 0) ∧
      (∀ m k : ℕ, intPairAdd (intPairClass m 0) (intPairClass k 0) = intPairClass (m + k) 0) := by
  refine ⟨?_, intPairAdd_intPairClass, ?_, fun m k => ?_⟩
  · rintro ⟨a, b⟩
    by_cases hab : b ≤ a
    · refine ⟨(a - b, 0), ⟨?_, Or.inl rfl⟩, ?_⟩
      · change a - b + b = 0 + a
        omega
      · rintro ⟨x, y⟩ ⟨hxy, h0⟩
        change x + b = y + a at hxy
        dsimp only at h0
        refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
    · refine ⟨(0, b - a), ⟨?_, Or.inr rfl⟩, ?_⟩
      · change 0 + b = b - a + a
        omega
      · rintro ⟨x, y⟩ ⟨hxy, h0⟩
        change x + b = y + a at hxy
        dsimp only at h0
        refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  · intro m k hmk
    have hmk' := (relQuotientMap_eq_iff intPairRel_equivalence).1 hmk
    change m + 0 = 0 + k at hmk'
    omega
  · rw [intPairAdd_intPairClass, Nat.add_zero]

/-! ### Partial and total orders -/

/-- A partial order on a set `A` is a relation on `A` that is reflexive, antisymmetric and
transitive. A set with a partial order is a partially ordered set, or poset. -/
@[book "def:partial-order"]
def RelPartialOrder (r : α → α → Prop) : Prop :=
  RelReflexive r ∧ RelAntisymmetric r ∧ RelTransitive r

/-- A total order on `A` is a partial order in which any two elements are comparable: for all
`a, b ∈ A`, `a ⪯ b` or `b ⪯ a`. A total order is also called a linear order. -/
@[book "def:total-order"]
def RelTotalOrder (r : α → α → Prop) : Prop :=
  RelPartialOrder r ∧ ∀ a b, r a b ∨ r b a

theorem relPartialOrder_iff (r : α → α → Prop) : RelPartialOrder r ↔ IsPartialOrder α r := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact { refl := h1, trans := h3, antisymm := h2 }
  · intro h
    exact ⟨fun a => Std.Refl.refl (r := r) a, fun a b => Std.Antisymm.antisymm (r := r) a b,
      fun a b c => IsTrans.trans (r := r) a b c⟩

theorem relTotalOrder_iff (r : α → α → Prop) : RelTotalOrder r ↔ IsLinearOrder α r := by
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact { refl := h1, trans := h3, antisymm := h2, total := h4 }
  · intro h
    exact ⟨(relPartialOrder_iff r).2 h.toIsPartialOrder, fun a b => Std.Total.total (r := r) a b⟩

/-- The order `≤` of a Mathlib partial order is a partial order. -/
theorem relPartialOrder_le [PartialOrder α] : RelPartialOrder (α := α) (· ≤ ·) :=
  ⟨le_refl, fun _ _ => le_antisymm, fun _ _ _ => le_trans⟩

/-- The order `≤` of a Mathlib linear order is a total order. -/
theorem relTotalOrder_le [LinearOrder α] : RelTotalOrder (α := α) (· ≤ ·) :=
  ⟨relPartialOrder_le, le_total⟩

/-- The strict relation `a ≺ b` of `⪯`: `a ⪯ b` and `a ≠ b`. -/
def relStrict (r : α → α → Prop) (a b : α) : Prop :=
  r a b ∧ a ≠ b

/-- Let `⪯` be a partial order on a finite set `A`. An element `b` covers `a` if `a ≺ b` and
there is no `c` with `a ≺ c ≺ b`. -/
@[book "def:hasse-diagram"]
def RelCovers (r : α → α → Prop) (a b : α) : Prop :=
  relStrict r a b ∧ ¬∃ c, relStrict r a c ∧ relStrict r c b

/-- The Hasse diagram of `⪯` draws each element as a dot, puts `b` higher than `a` whenever
`a ≺ b`, and joins `a` and `b` by a line whenever `b` covers `a`.

In Lean: the lines of the diagram, as the set of the pairs `(a, b)` such that `b` covers `a`. -/
@[book "def:hasse-diagram"]
def relHasseLines (r : α → α → Prop) : Set (α × α) :=
  {p | RelCovers r p.1 p.2}

/-- For the order `≤`, the strict relation is `<`. -/
theorem relStrict_le_iff [PartialOrder α] (a b : α) : relStrict (· ≤ ·) a b ↔ a < b :=
  lt_iff_le_and_ne.symm

/-- For the order `≤`, covering is Mathlib's `CovBy`, written `a ⋖ b`. -/
theorem relCovers_le_iff [PartialOrder α] (a b : α) : RelCovers (· ≤ ·) a b ↔ a ⋖ b := by
  simp only [RelCovers, relStrict_le_iff, CovBy, not_exists, not_and]

/-! ### Greatest and maximal elements -/

/-- Let `S ⊆ A`. An element `g ∈ S` is the greatest element of `S` if `x ⪯ g` for each
`x ∈ S`. -/
@[book "def:maximal-element"]
def RelGreatest (r : α → α → Prop) (S : Set α) (g : α) : Prop :=
  g ∈ S ∧ ∀ x ∈ S, r x g

/-- Let `S ⊆ A`. An element `m ∈ S` is a maximal element of `S` if no `x ∈ S` satisfies
`m ≺ x`. -/
@[book "def:maximal-element"]
def RelMaximal (r : α → α → Prop) (S : Set α) (m : α) : Prop :=
  m ∈ S ∧ ¬∃ x ∈ S, relStrict r m x

/-- The least element of `S`: the greatest element with the order turned round. -/
@[book "def:maximal-element"]
def RelLeast (r : α → α → Prop) (S : Set α) (l : α) : Prop :=
  l ∈ S ∧ ∀ x ∈ S, r l x

/-- A minimal element of `S`: a maximal element with the order turned round. -/
@[book "def:maximal-element"]
def RelMinimal (r : α → α → Prop) (S : Set α) (m : α) : Prop :=
  m ∈ S ∧ ¬∃ x ∈ S, relStrict r x m

theorem relGreatest_le_iff [PartialOrder α] (S : Set α) (g : α) :
    RelGreatest (· ≤ ·) S g ↔ IsGreatest S g :=
  Iff.rfl

theorem relLeast_le_iff [PartialOrder α] (S : Set α) (l : α) :
    RelLeast (· ≤ ·) S l ↔ IsLeast S l :=
  Iff.rfl

theorem relMaximal_le_iff [PartialOrder α] (S : Set α) (m : α) :
    RelMaximal (· ≤ ·) S m ↔ Maximal (· ∈ S) m := by
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun y hy hmy => ?_⟩
    by_contra hym
    exact h ⟨y, hy, hmy, fun e => hym (le_of_eq e.symm)⟩
  · rintro ⟨hm, h⟩
    refine ⟨hm, ?_⟩
    rintro ⟨x, hx, hmx, hne⟩
    exact hne (le_antisymm hmx (h hx hmx))

theorem relMinimal_le_iff [PartialOrder α] (S : Set α) (m : α) :
    RelMinimal (· ≤ ·) S m ↔ Minimal (· ∈ S) m := by
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun y hy hym => ?_⟩
    by_contra hmy
    exact h ⟨y, hy, hym, fun e => hmy (le_of_eq e.symm)⟩
  · rintro ⟨hm, h⟩
    refine ⟨hm, ?_⟩
    rintro ⟨x, hx, hxm, hne⟩
    exact hne (le_antisymm hxm (h hx hxm))

/-- Facts on greatest elements. Let `S ⊆ A`.

1. `S` has at most one greatest element.
2. A greatest element of `S` is a maximal element of `S`, and it is the only maximal element.
3. If `⪯` is a total order, then a maximal element of `S` is the greatest element of `S`.

In Lean: `r` is a partial order on `α`. -/
@[book "prop:rel-greatest-unique"]
theorem rel_greatest_unique {r : α → α → Prop} (h : RelPartialOrder r) (S : Set α) :
    (∀ g g', RelGreatest r S g → RelGreatest r S g' → g = g') ∧
      (∀ g, RelGreatest r S g → RelMaximal r S g ∧ ∀ m, RelMaximal r S m → m = g) ∧
      (RelTotalOrder r → ∀ m, RelMaximal r S m → RelGreatest r S m) := by
  obtain ⟨hrefl, hanti, _⟩ := h
  refine ⟨fun g g' hg hg' => hanti g g' (hg'.2 g hg.1) (hg.2 g' hg'.1),
    fun g hg => ⟨⟨hg.1, ?_⟩, fun m hm => ?_⟩, fun htot m hm => ⟨hm.1, fun x hx => ?_⟩⟩
  · rintro ⟨x, hx, hgx, hne⟩
    exact hne (hanti g x hgx (hg.2 x hx))
  · by_contra hne
    exact hm.2 ⟨g, hg.1, hg.2 m hm.1, hne⟩
  · rcases htot.2 x m with hxm | hmx
    · exact hxm
    · by_cases hxm : m = x
      · rw [hxm]
        exact hrefl x
      · exact (hm.2 ⟨x, hx, hmx, hxm⟩).elim

/-! ### Upper bounds and least upper bounds -/

/-- Let `S ⊆ A`. An element `u ∈ A` is an upper bound of `S` if `s ⪯ u` for each `s ∈ S`. -/
@[book "def:upper-bound"]
def RelUpperBound (r : α → α → Prop) (S : Set α) (u : α) : Prop :=
  ∀ s ∈ S, r s u

/-- An element `ℓ ∈ A` is a lower bound of `S` if `ℓ ⪯ s` for each `s ∈ S`. -/
@[book "def:upper-bound"]
def RelLowerBound (r : α → α → Prop) (S : Set α) (l : α) : Prop :=
  ∀ s ∈ S, r l s

/-- The set `S` is bounded above if it has an upper bound. -/
@[book "def:upper-bound"]
def RelBoundedAbove (r : α → α → Prop) (S : Set α) : Prop :=
  ∃ u, RelUpperBound r S u

/-- The set `S` is bounded below if it has a lower bound. -/
@[book "def:upper-bound"]
def RelBoundedBelow (r : α → α → Prop) (S : Set α) : Prop :=
  ∃ l, RelLowerBound r S l

theorem relUpperBound_le_iff [PartialOrder α] (S : Set α) (u : α) :
    RelUpperBound (· ≤ ·) S u ↔ u ∈ upperBounds S :=
  Iff.rfl

theorem relLowerBound_le_iff [PartialOrder α] (S : Set α) (l : α) :
    RelLowerBound (· ≤ ·) S l ↔ l ∈ lowerBounds S :=
  Iff.rfl

theorem relBoundedAbove_le_iff [PartialOrder α] (S : Set α) :
    RelBoundedAbove (· ≤ ·) S ↔ BddAbove S :=
  Iff.rfl

theorem relBoundedBelow_le_iff [PartialOrder α] (S : Set α) :
    RelBoundedBelow (· ≤ ·) S ↔ BddBelow S :=
  Iff.rfl

/-- Let `S ⊆ A`. An element `b ∈ A` is a least upper bound of `S` if

1. `b` is an upper bound of `S`, and
2. `b ⪯ u` for each upper bound `u` of `S`. -/
@[book "def:least-upper-bound"]
def RelLUB (r : α → α → Prop) (S : Set α) (b : α) : Prop :=
  RelUpperBound r S b ∧ ∀ u, RelUpperBound r S u → r b u

/-- A greatest lower bound is a lower bound that is above each lower bound. -/
@[book "def:least-upper-bound"]
def RelGLB (r : α → α → Prop) (S : Set α) (b : α) : Prop :=
  RelLowerBound r S b ∧ ∀ l, RelLowerBound r S l → r l b

theorem relLUB_le_iff [PartialOrder α] (S : Set α) (b : α) : RelLUB (· ≤ ·) S b ↔ IsLUB S b :=
  Iff.rfl

theorem relGLB_le_iff [PartialOrder α] (S : Set α) (b : α) : RelGLB (· ≤ ·) S b ↔ IsGLB S b :=
  Iff.rfl

/-- A set `S ⊆ A` has at most one least upper bound.

In Lean: `r` is a partial order on `α`. -/
@[book "prop:lub-unique"]
theorem rel_lub_unique {r : α → α → Prop} (h : RelPartialOrder r) (S : Set α) {b b' : α}
    (hb : RelLUB r S b) (hb' : RelLUB r S b') : b = b' :=
  h.2.1 b b' (hb.2 b' hb'.1) (hb'.2 b hb.1)

end Math3.F1
