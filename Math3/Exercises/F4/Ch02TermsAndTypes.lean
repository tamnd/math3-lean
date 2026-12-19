/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Int.Notation
import Math3.F4.Ch02TermsAndTypes

/-!
# F4 Formal Mathematics, Chapter 2: exercises

The Lean form of the exercises of Chapter 2 of F4 Formal Mathematics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solutions are in `Math3.Solutions.F4.Ch02TermsAndTypes`.

When an exercise asks you to define a function, the statement holds for each function that
satisfies the equations of the definition. The types `MyList` and `BTree` are those of the chapter,
in `Math3.F4.Ch02TermsAndTypes`.
-/

namespace Math3.Exercises.F4

open Math3.F4

/-- **Exercise (five functions).** Write each function with `fun`, and check it with `#eval`:
`x ↦ 3x + 1` on `ℤ`; the swap of the two parts of a pair in `ℕ × Bool`; the function that takes
`f : ℕ → ℕ` to `f 0 + f 1`; the composition `g ∘ f` for `f g : ℕ → ℕ`, as a function of `g` and
`f`; and the function that sends `n` to `[n, n, n]`.

In Lean: the statement holds the five functions at one value each. -/
@[book "exr:typ-five-funs"]
def TypFiveFuns : Prop :=
  (fun x : ℤ => 3 * x + 1) (-2) = -5 ∧ (fun p : ℕ × Bool => (p.2, p.1)) (3, true) = (true, 3) ∧
    (fun f : ℕ → ℕ => f 0 + f 1) (fun n => n + 10) = 21 ∧
    (fun g f : ℕ → ℕ => g ∘ f) (· + 1) (2 * ·) 5 = 11 ∧ (fun n : ℕ => [n, n, n]) 4 = [4, 4, 4]

/-- Replace `sorry` by your proof. -/
theorem typFiveFuns : TypFiveFuns := by
  sorry

/-- **Exercise (tautologies as terms).** Prove each statement with a term, with no tactic. -/
@[book "exr:typ-tautologies"]
def TypTautologies : Prop :=
  (∀ p q : Prop, p → q → p) ∧ (∀ p q : Prop, p ∧ q → p ∨ q) ∧
    (∀ p q r : Prop, (p → q → r) → (p → q) → p → r) ∧ (∀ p : Prop, ¬(p ∧ ¬p)) ∧
    ∀ p q : Prop, (p ∨ q) ∧ ¬p → q

/-- Replace `sorry` by your proof. -/
theorem typTautologies : TypTautologies := by
  sorry

/-- **Exercise (curry).** Prove with a term that `(p ∧ q → r) ↔ (p → q → r)`. Then explain how this
equivalence matches the curried form of a function of two arguments. -/
@[book "exr:typ-curry"]
def TypCurry : Prop :=
  ∀ p q r : Prop, (p ∧ q → r) ↔ (p → q → r)

/-- Replace `sorry` by your proof. -/
theorem typCurry : TypCurry := by
  sorry

/-- **Exercise (de Morgan).** Prove the three laws of de Morgan as terms. The third one needs the
excluded middle: start with `(Classical.em p).elim`. -/
@[book "exr:typ-de-morgan"]
def TypDeMorgan : Prop :=
  (∀ p q : Prop, ¬(p ∨ q) ↔ ¬p ∧ ¬q) ∧ (∀ p q : Prop, ¬p ∨ ¬q → ¬(p ∧ q)) ∧
    ∀ p q : Prop, ¬(p ∧ q) → ¬p ∨ ¬q

/-- Replace `sorry` by your proof. -/
theorem typDeMorgan : TypDeMorgan := by
  sorry

/-- **Exercise (exists).** Prove with terms that `(∃ x, P x ∧ Q x) → (∃ x, P x) ∧ (∃ x, Q x)` and
that `(¬∃ x, P x) ↔ ∀ x, ¬P x`, for predicates on `ℕ`. Then show that the converse of the first
statement is false, with an example of `P` and `Q`. -/
@[book "exr:typ-exists"]
def TypExists : Prop :=
  (∀ P Q : ℕ → Prop, (∃ x, P x ∧ Q x) → (∃ x, P x) ∧ (∃ x, Q x)) ∧
    (∀ P : ℕ → Prop, (¬∃ x, P x) ↔ ∀ x, ¬P x) ∧
    ¬∀ P Q : ℕ → Prop, (∃ x, P x) ∧ (∃ x, Q x) → ∃ x, P x ∧ Q x

/-- Replace `sorry` by your proof. -/
theorem typExists : TypExists := by
  sorry

/-- **Exercise (the size of a tree).** Define `BTree.size`, the number of nodes `node` of a tree.
Prove that `t.mirror.size = t.size` for each tree `t`, by induction on `t`. -/
@[book "exr:typ-tree-size"]
def TypTreeSize : Prop :=
  ∀ size : BTree → ℕ, size .leaf = 0 → (∀ l a r, size (.node l a r) = size l + 1 + size r) →
    ∀ t, size t.mirror = size t

/-- Replace `sorry` by your proof. -/
theorem typTreeSize : TypTreeSize := by
  sorry

/-- **Exercise (append).** Define `append : MyList α → MyList α → MyList α` by recursion on the
first list. Prove that `append nil l = l` and that `append l nil = l`. Which of the two proofs is
`rfl`, and why? -/
@[book "exr:typ-append"]
def TypAppend : Prop :=
  ∀ (α : Type) (append : MyList α → MyList α → MyList α), (∀ l, append .nil l = l) →
    (∀ a k l, append (.cons a k) l = .cons a (append k l)) →
    (∀ l, append .nil l = l) ∧ ∀ l, append l .nil = l

/-- Replace `sorry` by your proof. -/
theorem typAppend : TypAppend := by
  sorry

/-- **Exercise (the first term of a list).** Define `head? : List α → Option α`, which gives the
first term of a list, or `none` for the empty list. Prove that `head? (a :: l) = some a`, and that
`head? l = none` exactly when `l = []`. -/
@[book "exr:typ-option"]
def TypOption : Prop :=
  ∀ (α : Type) (head? : List α → Option α), head? [] = none → (∀ a l, head? (a :: l) = some a) →
    (∀ a l, head? (a :: l) = some a) ∧ ∀ l, head? l = none ↔ l = []

/-- Replace `sorry` by your proof. -/
theorem typOption : TypOption := by
  sorry

/-- **Exercise (rfl or not).** For each equation with `n : ℕ`, say whether `rfl` proves it:
`n + 1 = Nat.succ n`, `1 + n = Nat.succ n`, `n * 0 = 0`, `0 * n = 0`, `n * 1 = n`, `2 * 3 = 6` and
`[1, 2] ++ [3] = [1, 2, 3]`. For each one that is not `rfl`, find the lemma that proves it. -/
@[book "exr:typ-rfl-or-not"]
def TypRflOrNot : Prop :=
  (∀ n : ℕ, n + 1 = Nat.succ n) ∧ (∀ n : ℕ, 1 + n = Nat.succ n) ∧ (∀ n : ℕ, n * 0 = 0) ∧
    (∀ n : ℕ, 0 * n = 0) ∧ (∀ n : ℕ, n * 1 = n) ∧ 2 * 3 = 6 ∧ [1, 2] ++ [3] = [1, 2, 3]

/-- Replace `sorry` by your proof. -/
theorem typRflOrNot : TypRflOrNot := by
  sorry

/-- The natural numbers of F1, as an inductive type. -/
inductive MyNat where
  | zero : MyNat
  | succ (n : MyNat) : MyNat

namespace MyNat

/-- Addition by recursion on the second argument. -/
def add : MyNat → MyNat → MyNat
  | m, zero => m
  | m, succ n => succ (add m n)

/-- Addition by recursion on the first argument. -/
def add' : MyNat → MyNat → MyNat
  | zero, n => n
  | succ m, n => succ (add' m n)

end MyNat

/-- **Exercise (addition on the left).** On the type `MyNat`, `add` is defined by recursion on the
second argument and `add'` by recursion on the first. Prove that `add' m n = add m n`. Find first
which equations of each function hold by `rfl`. -/
@[book "exr:typ-add-left"]
def TypAddLeft : Prop :=
  ∀ m n : MyNat, MyNat.add' m n = MyNat.add m n

/-- Replace `sorry` by your proof. -/
theorem typAddLeft : TypAddLeft := by
  sorry

/-- The even numbers, as an inductive family. -/
inductive Ev : ℕ → Prop where
  | zero : Ev 0
  | step (n : ℕ) : Ev n → Ev (n + 2)

/-- **Exercise (even numbers).** With the even numbers defined as an inductive family `Ev`, prove
that `Ev n ↔ n % 2 = 0`. -/
@[book "exr:typ-even"]
def TypEven : Prop :=
  ∀ n : ℕ, Ev n ↔ n % 2 = 0

/-- Replace `sorry` by your proof. -/
theorem typEven : TypEven := by
  sorry

/-- **Exercise (the recursor of trees).** Write the function `BTree.sum` with the recursor
`BTree.rec` in place of the cases, and prove that the two definitions agree on each tree.

In Lean: the statement holds the definition by the recursor. -/
@[book "exr:typ-btree-rec"]
def TypBtreeRec : Prop :=
  ∀ t : BTree, BTree.rec (motive := fun _ => ℕ) 0 (fun _ a _ sl sr => sl + a + sr) t = t.sum

/-- Replace `sorry` by your proof. -/
theorem typBtreeRec : TypBtreeRec := by
  sorry

/-- **Exercise (Ackermann).** The Ackermann function is defined by `A(0, n) = n + 1`,
`A(m + 1, 0) = A(m, 1)` and `A(m + 1, n + 1) = A(m, A(m + 1, n))`. Define it in Lean, with a
`termination_by` clause that orders the pairs of arguments by the first and then by the second.

In Lean: the statement says that a function with the three equations exists, and that
`A(2, 3) = 9`. -/
@[book "exr:typ-ackermann"]
def TypAckermann : Prop :=
  ∃ A : ℕ → ℕ → ℕ, (∀ n, A 0 n = n + 1) ∧ (∀ m, A (m + 1) 0 = A m 1) ∧
    (∀ m n, A (m + 1) (n + 1) = A m (A (m + 1) n)) ∧ A 2 3 = 9

/-- Replace `sorry` by your proof. -/
theorem typAckermann : TypAckermann := by
  sorry

end Math3.Exercises.F4
