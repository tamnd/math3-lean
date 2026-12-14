/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Bool.Basic
import Math3.Core

/-!
# F1 Chapter 1: Statements and connectives

This module states and proves the results of Chapter 1 of the volume F1.

* A statement is a `Prop`. Its truth value `truthValue p : Bool` is `true` when `p` holds and
  `false` when it does not. The logic of the book is classical, so each statement has a truth
  value.
* The connectives of the book act on truth values: `neg`, `conj`, `disj`, `imp` and `biimp` are
  functions of `Bool`, given by their truth tables. The lemmas `truthValue_not`, `truthValue_and`
  and the others show that the truth value of `¬p`, `p ∧ q`, `p ∨ q`, `p → q` and `p ↔ q` is the
  value of the connective at the truth values of `p` and `q`.
* A formula in the letters of a type `ι` is a function `(ι → Bool) → Bool`, from the rows of its
  truth table to truth values. `LogEquiv`, `IsTautology`, `IsContradiction` and `IsValidArgument`
  are the definitions of the book for such formulas.
* The laws of logic, the contrapositive and the three valid argument forms are stated for
  statements `p q r : Prop`, in the form that Mathlib uses. Each law also has a truth table form
  over `Bool`, which `decide` checks row by row.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F1

/-! ### Statements and truth values -/

open Classical in
/-- A statement is a sentence that is either true or false, and not both. The truth value of a
statement is T when the statement is true and F when it is false.

In Lean: a statement is a `p : Prop`, and its truth value is `true` or `false`. -/
@[book "def:statement"]
noncomputable def truthValue (p : Prop) : Bool :=
  decide p

theorem truthValue_eq_true_iff (p : Prop) : truthValue p = true ↔ p := by
  classical
  simp [truthValue]

theorem truthValue_eq_false_iff (p : Prop) : truthValue p = false ↔ ¬p := by
  classical
  simp [truthValue]

/-- Each statement is true or false, and not both. -/
theorem true_or_false_and_not_both (p : Prop) : (p ∨ ¬p) ∧ ¬(p ∧ ¬p) :=
  ⟨Classical.em p, fun h => h.2 h.1⟩

/-- Two statements have the same truth value exactly when each one holds if and only if the
other does. -/
theorem truthValue_eq_iff (p q : Prop) : truthValue p = truthValue q ↔ (p ↔ q) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [truthValue, hp, hq]

/-! ### Connectives -/

/-- A connective makes a new statement from given statements, and the truth value of the new
statement depends only on the truth values of the given ones. The negation `¬p` is true when `p`
is false, and false when `p` is true.

In Lean: the truth table of the negation. -/
@[book "def:connective"]
def neg : Bool → Bool
  | true => false
  | false => true

/-- The conjunction `p ∧ q` is true when both `p` and `q` are true, and false otherwise.

In Lean: the truth table of the conjunction. -/
@[book "def:connective"]
def conj : Bool → Bool → Bool
  | true, true => true
  | _, _ => false

/-- The disjunction `p ∨ q` is true when at least one of `p` and `q` is true, and false when
both are false.

In Lean: the truth table of the disjunction. -/
@[book "def:connective"]
def disj : Bool → Bool → Bool
  | false, false => false
  | _, _ => true

theorem truthValue_not (p : Prop) : truthValue (¬p) = neg (truthValue p) := by
  classical
  by_cases hp : p <;> simp [truthValue, neg, hp]

theorem truthValue_and (p q : Prop) :
    truthValue (p ∧ q) = conj (truthValue p) (truthValue q) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [truthValue, conj, hp, hq]

theorem truthValue_or (p q : Prop) :
    truthValue (p ∨ q) = disj (truthValue p) (truthValue q) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [truthValue, disj, hp, hq]

/-- The implication `p ⇒ q` is false when `p` is true and `q` is false, and true in the other
three cases.

In Lean: the truth table of the implication. A statement `p → q` has the truth value
`imp (truthValue p) (truthValue q)`, by `truthValue_imp`. -/
@[book "def:implication"]
def imp : Bool → Bool → Bool
  | true, false => false
  | _, _ => true

theorem truthValue_imp (p q : Prop) :
    truthValue (p → q) = imp (truthValue p) (truthValue q) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [truthValue, imp, hp, hq]

/-- The biconditional `p ⇔ q` is true when `p` and `q` have the same truth value, and false when
they have different truth values.

In Lean: the truth table of the biconditional. A statement `p ↔ q` has the truth value
`biimp (truthValue p) (truthValue q)`, by `truthValue_iff`. -/
@[book "def:stmt-biconditional"]
def biimp (a b : Bool) : Bool :=
  a == b

theorem truthValue_iff (p q : Prop) :
    truthValue (p ↔ q) = biimp (truthValue p) (truthValue q) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [truthValue, biimp, hp, hq]

/-! ### Logical equivalence -/

/-- Two formulas `A` and `B` are logically equivalent when they have the same truth value in each
row of the truth table of all the letters that occur in them.

In Lean: a formula in the letters of `ι` is a function from the rows `v : ι → Bool` of the truth
table to the truth values. -/
@[book "def:logical-equivalence"]
def LogEquiv {ι : Type*} (A B : (ι → Bool) → Bool) : Prop :=
  ∀ v, A v = B v

theorem LogEquiv.refl {ι : Type*} (A : (ι → Bool) → Bool) : LogEquiv A A :=
  fun _ => rfl

theorem LogEquiv.symm {ι : Type*} {A B : (ι → Bool) → Bool} (h : LogEquiv A B) : LogEquiv B A :=
  fun v => (h v).symm

theorem LogEquiv.trans {ι : Type*} {A B C : (ι → Bool) → Bool} (h : LogEquiv A B)
    (h' : LogEquiv B C) : LogEquiv A C :=
  fun v => (h v).trans (h' v)

/-- De Morgan's laws: `¬(p ∧ q) ≡ ¬p ∨ ¬q` and `¬(p ∨ q) ≡ ¬p ∧ ¬q`.

In Lean: Mathlib's `not_and_or` and `not_or`. -/
@[book "prop:de-morgan-logic"]
theorem de_morgan (p q : Prop) : (¬(p ∧ q) ↔ ¬p ∨ ¬q) ∧ (¬(p ∨ q) ↔ ¬p ∧ ¬q) :=
  ⟨not_and_or, not_or⟩

/-- De Morgan's laws as truth tables: the two sides agree in each of the four rows. -/
theorem de_morgan_table :
    LogEquiv (fun v : Fin 2 → Bool => neg (conj (v 0) (v 1)))
        (fun v => disj (neg (v 0)) (neg (v 1))) ∧
      LogEquiv (fun v : Fin 2 → Bool => neg (disj (v 0) (v 1)))
        (fun v => conj (neg (v 0)) (neg (v 1))) := by
  refine ⟨fun v => ?_, fun v => ?_⟩ <;>
    · dsimp only
      generalize v 0 = a
      generalize v 1 = b
      cases a <;> cases b <;> rfl

/-- The laws of logic, for statements `p`, `q` and `r`.

1. Double negation: `¬¬p ≡ p`.
2. Commutative laws: `p ∧ q ≡ q ∧ p` and `p ∨ q ≡ q ∨ p`.
3. Associative laws: `(p ∧ q) ∧ r ≡ p ∧ (q ∧ r)` and `(p ∨ q) ∨ r ≡ p ∨ (q ∨ r)`.
4. Distributive laws: `p ∧ (q ∨ r) ≡ (p ∧ q) ∨ (p ∧ r)` and
   `p ∨ (q ∧ r) ≡ (p ∨ q) ∧ (p ∨ r)`.
5. Idempotent laws: `p ∧ p ≡ p` and `p ∨ p ≡ p`. -/
@[book "prop:stmt-laws"]
theorem laws (p q r : Prop) :
    (¬¬p ↔ p) ∧
    ((p ∧ q ↔ q ∧ p) ∧ (p ∨ q ↔ q ∨ p)) ∧
    (((p ∧ q) ∧ r ↔ p ∧ (q ∧ r)) ∧ ((p ∨ q) ∨ r ↔ p ∨ (q ∨ r))) ∧
    ((p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r)) ∧ (p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r))) ∧
    ((p ∧ p ↔ p) ∧ (p ∨ p ↔ p)) :=
  ⟨not_not, ⟨and_comm, or_comm⟩, ⟨and_assoc, or_assoc⟩, ⟨and_or_left, or_and_left⟩,
    ⟨and_self_iff, or_self_iff⟩⟩

/-- An implication as an "or": `p ⇒ q ≡ ¬p ∨ q`.

In Lean: Mathlib's `imp_iff_not_or`. -/
@[book "prop:implication-as-or"]
theorem implication_as_or (p q : Prop) : (p → q) ↔ ¬p ∨ q :=
  imp_iff_not_or

/-- The same law as a truth table, in each of the four rows. -/
theorem implication_as_or_table :
    LogEquiv (fun v : Fin 2 → Bool => imp (v 0) (v 1)) (fun v => disj (neg (v 0)) (v 1)) := by
  intro v
  dsimp only
  generalize v 0 = a
  generalize v 1 = b
  cases a <;> cases b <;> rfl

/-- An implication and its contrapositive: `p ⇒ q ≡ ¬q ⇒ ¬p`.

In Lean: Mathlib's `not_imp_not`, read from right to left. -/
@[book "prop:contrapositive"]
theorem contrapositive (p q : Prop) : (p → q) ↔ (¬q → ¬p) :=
  not_imp_not.symm

/-- A biconditional as two implications: `p ⇔ q ≡ (p ⇒ q) ∧ (q ⇒ p)`.

In Lean: Mathlib's `iff_iff_implies_and_implies`. -/
@[book "prop:stmt-iff-two-implications"]
theorem iff_two_implications (p q : Prop) : (p ↔ q) ↔ (p → q) ∧ (q → p) :=
  iff_iff_implies_and_implies

/-! ### Tautologies and valid arguments -/

/-- A formula is a tautology when it is true in every row of its truth table, and a
contradiction when it is false in every row. -/
@[book "def:tautology"]
def IsTautology {ι : Type*} (A : (ι → Bool) → Bool) : Prop :=
  ∀ v, A v = true

/-- A formula is a contradiction when it is false in every row of its truth table. -/
@[book "def:tautology"]
def IsContradiction {ι : Type*} (A : (ι → Bool) → Bool) : Prop :=
  ∀ v, A v = false

/-- The law of the excluded middle `p ∨ ¬p` is a tautology. -/
theorem isTautology_excluded_middle :
    IsTautology (fun v : Fin 1 → Bool => disj (v 0) (neg (v 0))) := by
  intro v
  dsimp only
  generalize v 0 = a
  cases a <;> rfl

/-- Two formulas are logically equivalent exactly when their biconditional is a tautology. -/
theorem logEquiv_iff_isTautology {ι : Type*} (A B : (ι → Bool) → Bool) :
    LogEquiv A B ↔ IsTautology (fun v => biimp (A v) (B v)) := by
  refine forall_congr' fun v => ?_
  dsimp only
  cases A v <;> cases B v <;> decide

/-- An argument with premises `A₁, …, Aₙ` and conclusion `B` is a valid argument when `B` is true
in each row of the truth table where all of `A₁, …, Aₙ` are true.

In Lean: the premises are a list of formulas. -/
@[book "def:stmt-valid-argument"]
def IsValidArgument {ι : Type*} (premises : List ((ι → Bool) → Bool)) (B : (ι → Bool) → Bool) :
    Prop :=
  ∀ v, (∀ A ∈ premises, A v = true) → B v = true

/-- The "and" of a list of formulas. -/
def conjAll {ι : Type*} : List ((ι → Bool) → Bool) → (ι → Bool) → Bool
  | [], _ => true
  | A :: As, v => conj (A v) (conjAll As v)

theorem conjAll_eq_true_iff {ι : Type*} (As : List ((ι → Bool) → Bool)) (v : ι → Bool) :
    conjAll As v = true ↔ ∀ A ∈ As, A v = true := by
  induction As with
  | nil => simp [conjAll]
  | cons A As ih =>
    rw [List.forall_mem_cons, ← ih, conjAll]
    cases A v <;> cases conjAll As v <;> decide

/-- In other words, an argument is valid exactly when the formula `(A₁ ∧ ⋯ ∧ Aₙ) ⇒ B` is a
tautology. -/
theorem isValidArgument_iff_isTautology {ι : Type*} (premises : List ((ι → Bool) → Bool))
    (B : (ι → Bool) → Bool) :
    IsValidArgument premises B ↔ IsTautology (fun v => imp (conjAll premises v) (B v)) := by
  refine forall_congr' fun v => ?_
  rw [← conjAll_eq_true_iff]
  dsimp only
  cases conjAll premises v <;> cases B v <;> decide

/-- Three valid argument forms, for statements `p`, `q` and `r`.

1. Modus ponens: from `p ⇒ q` and `p`, conclude `q`.
2. Modus tollens: from `p ⇒ q` and `¬q`, conclude `¬p`.
3. The chain rule: from `p ⇒ q` and `q ⇒ r`, conclude `p ⇒ r`. -/
@[book "prop:stmt-argument-forms"]
theorem argument_forms (p q r : Prop) :
    ((p → q) → p → q) ∧ ((p → q) → ¬q → ¬p) ∧ ((p → q) → (q → r) → (p → r)) :=
  ⟨fun hpq hp => hpq hp, fun hpq hnq hp => hnq (hpq hp), fun hpq hqr hp => hqr (hpq hp)⟩

/-- The three forms are valid arguments in the sense of truth tables. -/
theorem argument_forms_valid :
    IsValidArgument [fun v : Fin 3 → Bool => imp (v 0) (v 1), fun v => v 0] (fun v => v 1) ∧
    IsValidArgument [fun v : Fin 3 → Bool => imp (v 0) (v 1), fun v => neg (v 1)]
      (fun v => neg (v 0)) ∧
    IsValidArgument [fun v : Fin 3 → Bool => imp (v 0) (v 1), fun v => imp (v 1) (v 2)]
      (fun v => imp (v 0) (v 2)) := by
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩ <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      generalize v 0 = a
      generalize v 1 = b
      generalize v 2 = c
      cases a <;> cases b <;> cases c <;> decide

end Math3.F1
