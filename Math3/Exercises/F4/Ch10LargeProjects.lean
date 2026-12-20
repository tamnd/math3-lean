/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Group.Irreducible.Defs
import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Int.Notation
import Mathlib.Logic.Relation
import Mathlib.RingTheory.Coprime.Basic
import Math3.Core

/-!
# F4 Formal Mathematics, Chapter 10: exercises

The Lean form of the exercises of Chapter 10 of F4 Formal Mathematics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solutions are in `Math3.Solutions.F4.Ch10LargeProjects`.

The predicate `Ready` of the first exercise comes first: a node of a blueprint is ready when it is
not done and each node that it uses is done.
-/

namespace Math3.Exercises.F4

/-- A node `b` is ready when it is not done and each node that it uses is done. The relation
`uses a b` says that the node `b` uses the node `a`. -/
def Ready {α : Type} (uses : α → α → Prop) (done : Set α) (b : α) : Prop :=
  b ∉ done ∧ ∀ a, uses a b → a ∈ done

/-- **Exercise (ready nodes in Lean).** Formalize the proposition on ready nodes. Take a type `α`
of nodes, a relation `uses : α → α → Prop` for the arcs and a set `done : Set α`. Define
`Ready uses done b`. Prove that two ready nodes do not use each other. Then prove that some node is
ready when `α` is finite, `uses` has no cycle, and some node is not done. Say that there is no
cycle with `Relation.TransGen`.

In Lean: the predicate is `Ready`, and the statement holds the two claims. -/
@[book "exr:blue-ready-lean"]
def BlueReadyLean : Prop :=
  (∀ (α : Type) (uses : α → α → Prop) (done : Set α) (a b : α),
      Ready uses done a → Ready uses done b → ¬uses a b) ∧
    ∀ (α : Type) [Finite α] (uses : α → α → Prop), (∀ a, ¬Relation.TransGen uses a a) →
      ∀ done : Set α, (∃ b, b ∉ done) → ∃ b, Ready uses done b

/-- Replace `sorry` by your proof. -/
theorem blueReadyLean : BlueReadyLean := by
  sorry

/-- **Exercise (two nodes of a blueprint).** Prove two nodes of the blueprint of Section 10.2 in
Lean, over the integers. First the lemma `lem:div-coprime-divides`: if `IsCoprime a b` and
`a ∣ b * c`, then `a ∣ c`. Use only the definition of `IsCoprime`. Then Euclid's lemma for an
irreducible `p : ℤ`, with the first lemma and `Irreducible.coprime_iff_not_dvd`.

In Lean: the statement holds the two lemmas. -/
@[book "exr:blue-two-nodes"]
def BlueTwoNodes : Prop :=
  (∀ a b c : ℤ, IsCoprime a b → a ∣ b * c → a ∣ c) ∧
    ∀ p a b : ℤ, Irreducible p → p ∣ a * b → p ∣ a ∨ p ∣ b

/-- Replace `sorry` by your proof. -/
theorem blueTwoNodes : BlueTwoNodes := by
  sorry

end Math3.Exercises.F4
