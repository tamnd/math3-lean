/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.Notation
import Math3.Core

/-!
# F4 Chapter 2: terms, types and propositions

This module states and proves the results of Chapter 2 of the volume F4.

* Proof irrelevance: two proofs of one statement are equal.
* The inductive types `MyList` and `BTree` of the chapter, with the functions on them.
* The recursor of `ℕ` and the uniqueness of the function that it gives.
* `0 + n = n` by induction, as a term and as a tactic proof.

Most definitions of the chapter describe the type theory of Lean itself: typed terms, function
types, universes, inductive types, recursors and definitional equality. They are primitives of
Lean, not declarations, so they have no tie here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F4

/-! ### Propositions as types -/

/-- **Proposition (Proof irrelevance).** For each `p : Prop` and all `h₁ h₂ : p`, `h₁ = h₂`.

The proof is `rfl`: the kernel treats any two proofs of the same statement as the same term. -/
@[book "prop:typ-proof-irrelevance"]
theorem proof_irrelevance (p : Prop) (h₁ h₂ : p) : h₁ = h₂ :=
  rfl

/-! ### Inductive types -/

/-- The lists of the chapter: a list is empty, or a first term and the rest of the list. -/
inductive MyList (α : Type) where
  | nil : MyList α
  | cons (a : α) (l : MyList α) : MyList α

/-- The binary trees of the chapter, with a natural number at each node. -/
inductive BTree where
  | leaf : BTree
  | node (l : BTree) (a : ℕ) (r : BTree) : BTree

/-- The sum of the numbers at the nodes of a tree. -/
def BTree.sum : BTree → ℕ
  | leaf => 0
  | node l a r => l.sum + a + r.sum

/-- The mirror image of a tree: each node swaps its two subtrees. -/
def BTree.mirror : BTree → BTree
  | leaf => leaf
  | node l a r => node r.mirror a l.mirror

/-! ### Recursion -/

/-- **Theorem (The recursor of ℕ).** Let `α` be a type, `z : α` and `s : ℕ → α → α`. The function
`f = Nat.rec z s` satisfies `f 0 = z` and `f (n + 1) = s n (f n)` for each `n`. Each function
`g : ℕ → α` with `g 0 = z` and `g (n + 1) = s n (g n)` for each `n` is equal to `f`. -/
@[book "thm:typ-nat-rec"]
theorem nat_rec {α : Type} (z : α) (s : ℕ → α → α) (f : ℕ → α)
    (hf : f = fun n => Nat.rec (motive := fun _ => α) z s n) :
    (f 0 = z ∧ ∀ n, f (n + 1) = s n (f n)) ∧
      ∀ g : ℕ → α, g 0 = z → (∀ n, g (n + 1) = s n (g n)) → g = f := by
  subst hf
  refine ⟨⟨rfl, fun _ => rfl⟩, fun g h0 hs => ?_⟩
  funext n
  induction n with
  | zero => exact h0
  | succ k ih => exact (hs k).trans (congrArg (s k) ih)

/-! ### Definitional equality -/

/-- **Proposition (Zero on the left).** For each `n : ℕ`, `0 + n = n`.

The proof is `Nat.rec` with the motive `fun n => 0 + n = n`; `zero_add'` is the same proof by
the tactic `induction`. -/
@[book "prop:typ-zero-add"]
theorem zero_add (n : ℕ) : 0 + n = n :=
  Nat.rec (motive := fun n => 0 + n = n) rfl (fun _ ih => congrArg (· + 1) ih) n

/-- The proof of `0 + n = n` by the tactic `induction`. -/
theorem zero_add' (n : ℕ) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, ih]

end Math3.F4
