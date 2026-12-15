/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Set.Insert
import Math3.Core

/-!
# F1 Chapter 2: Quantifiers

This module states and proves the results of Chapter 2 of the volume F1.

* A predicate on a domain `D` is a function `P : D → Prop`, and its truth set `truthSet P` is the
  Mathlib set `{a | P a}`.
* The quantifiers of the book are `ForAll P` and `ThereExists P`, equal to Lean's `∀ x, P x` and
  `∃ x, P x`. The first says that the truth set is the whole domain, the second that it is not
  empty. On the domain 1, 2, 3 they are a long "and" and a long "or".
* The swap rule for negations is Mathlib's `not_forall` and `not_exists`, and `∃ y ∀ x` implies
  `∀ x ∃ y`.
* Unique existence `UniqueExists P` is Lean's `∃! x, P x`. It holds exactly when the truth set
  has one element, and it has the second form "at least one and at most one".

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F1

variable {D : Type*}

/-! ### Predicates and truth sets -/

/-- Let `D` be a collection of objects. A predicate on `D` is a sentence `P(x)` with a letter `x`
such that `P(a)` is a statement for each object `a` of `D`. The collection `D` is the domain of
the predicate.

In Lean: the domain is a type `D`, and a predicate on `D` is a function `D → Prop`. -/
@[book "def:predicate"]
abbrev Predicate (D : Type*) : Type _ :=
  D → Prop

/-- The truth set of a predicate `P` is the collection of the objects `a` of `D` for which `P(a)`
is true.

In Lean: the truth set is a Mathlib `Set D`. -/
@[book "def:predicate"]
def truthSet (P : Predicate D) : Set D :=
  {a | P a}

theorem truthSet_eq (P : Predicate D) : truthSet P = Set.ofPred P :=
  rfl

theorem mem_truthSet (P : Predicate D) (a : D) : a ∈ truthSet P ↔ P a :=
  Iff.rfl

/-! ### For all and there exists -/

/-- Let `P(x)` be a predicate on a domain `D`. The statement `∀ x P(x)`, read "for all `x`,
`P(x)`", is true when `P(a)` is true for each object `a` of `D`, and false otherwise. The symbol
`∀` is the universal quantifier. -/
@[book "def:universal-quantifier"]
def ForAll (P : Predicate D) : Prop :=
  ∀ a, P a

theorem forAll_iff (P : Predicate D) : ForAll P ↔ ∀ x, P x :=
  Iff.rfl

/-- `∀ x P(x)` says that the truth set of `P` is the whole domain. -/
theorem forAll_iff_truthSet_eq_univ (P : Predicate D) : ForAll P ↔ truthSet P = Set.univ :=
  Set.eq_univ_iff_forall.symm

/-- Let `P(x)` be a predicate on a domain `D`. The statement `∃ x P(x)`, read "there exists `x`
with `P(x)`", is true when `P(a)` is true for at least one object `a` of `D`, and false otherwise.
The symbol `∃` is the existential quantifier. -/
@[book "def:existential-quantifier"]
def ThereExists (P : Predicate D) : Prop :=
  ∃ a, P a

theorem thereExists_iff (P : Predicate D) : ThereExists P ↔ ∃ x, P x :=
  Iff.rfl

/-- `∃ x P(x)` says that the truth set of `P` is not empty. -/
theorem thereExists_iff_truthSet_nonempty (P : Predicate D) :
    ThereExists P ↔ (truthSet P).Nonempty :=
  Iff.rfl

/-- On the domain 1, 2, 3 the quantifiers are a long "and" and a long "or":
`∀ x P(x) ≡ P(1) ∧ P(2) ∧ P(3)` and `∃ x P(x) ≡ P(1) ∨ P(2) ∨ P(3)`. -/
theorem quantifiers_small_domain (P : ℕ → Prop) :
    ((∀ x ∈ ({1, 2, 3} : Set ℕ), P x) ↔ P 1 ∧ P 2 ∧ P 3) ∧
      ((∃ x ∈ ({1, 2, 3} : Set ℕ), P x) ↔ P 1 ∨ P 2 ∨ P 3) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, and_self]

/-! ### Negating quantifiers -/

/-- Negation of "for all". Let `P(x)` be a predicate on a domain `D`. Then `¬ ∀ x P(x)` and
`∃ x ¬P(x)` have the same truth value.

In Lean: Mathlib's `not_forall`. -/
@[book "prop:negate-forall"]
theorem negate_forall (P : Predicate D) : (¬∀ x, P x) ↔ ∃ x, ¬P x :=
  not_forall

/-- Negation of "there exists". Let `P(x)` be a predicate on a domain `D`. Then `¬ ∃ x P(x)` and
`∀ x ¬P(x)` have the same truth value.

In Lean: Mathlib's `not_exists`. -/
@[book "prop:negate-exists"]
theorem negate_exists (P : Predicate D) : (¬∃ x, P x) ↔ ∀ x, ¬P x :=
  not_exists

/-- The condition stays: the negation of `∀ x > 0, P(x)` is `∃ x > 0, ¬P(x)`, and the negation
of `∃ x > 0, P(x)` is `∀ x > 0, ¬P(x)`. Here the condition is any predicate `C`. -/
theorem negate_with_condition (C P : Predicate D) :
    ((¬∀ x, C x → P x) ↔ ∃ x, C x ∧ ¬P x) ∧ ((¬∃ x, C x ∧ P x) ↔ ∀ x, C x → ¬P x) := by
  constructor
  · rw [not_forall]
    exact exists_congr fun _ => not_imp
  · rw [not_exists]
    exact forall_congr' fun _ => not_and

/-! ### Nested quantifiers -/

/-- `∃∀` implies `∀∃`. Let `P(x, y)` be a predicate of two letters. If `∃ y ∀ x P(x, y)` is
true, then `∀ x ∃ y P(x, y)` is true.

In Lean: the letters `x` and `y` have their own domains `X` and `Y`. -/
@[book "prop:exists-forall-implies-forall-exists"]
theorem exists_forall_imp_forall_exists {X Y : Type*} (P : X → Y → Prop) :
    (∃ y, ∀ x, P x y) → ∀ x, ∃ y, P x y :=
  fun ⟨b, hb⟩ a => ⟨b, hb a⟩

/-- Two quantifiers of the same kind can change places. -/
theorem quantifiers_same_kind {X Y : Type*} (P : X → Y → Prop) :
    ((∀ x, ∀ y, P x y) ↔ ∀ y, ∀ x, P x y) ∧ ((∃ x, ∃ y, P x y) ↔ ∃ y, ∃ x, P x y) :=
  ⟨forall_comm, exists_comm⟩

/-! ### Unique existence -/

/-- Unique existence. Let `P(x)` be a predicate on a domain `D`. The statement `∃! x P(x)`, read
"there exists exactly one `x` with `P(x)`", means `∃ x (P(x) ∧ ∀ y (P(y) ⇒ y = x))`. -/
@[book "def:unique-existence"]
def UniqueExists (P : Predicate D) : Prop :=
  ∃ x, P x ∧ ∀ y, P y → y = x

/-- Unique existence is Lean's `∃! x, P x`. -/
theorem uniqueExists_iff (P : Predicate D) : UniqueExists P ↔ ∃! x, P x :=
  Iff.rfl

/-- `∃! x P(x)` is true when the truth set of `P` has exactly one object. -/
theorem uniqueExists_iff_truthSet_eq_singleton (P : Predicate D) :
    UniqueExists P ↔ ∃ a, truthSet P = {a} := by
  simp only [UniqueExists, Set.eq_singleton_iff_unique_mem, mem_truthSet]

/-- The second form: `∃! x P(x)` has the same truth value as
`∃ x P(x) ∧ ∀ b ∀ c (P(b) ∧ P(c) ⇒ b = c)`. -/
theorem uniqueExists_iff_exists_and_unique (P : Predicate D) :
    UniqueExists P ↔ (∃ x, P x) ∧ ∀ b c, P b ∧ P c → b = c := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨⟨x, hx⟩, fun b c ⟨hb, hc⟩ => (h b hb).trans (h c hc).symm⟩
  · rintro ⟨⟨x, hx⟩, h⟩
    exact ⟨x, hx, fun y hy => h y x ⟨hy, hx⟩⟩

end Math3.F1
