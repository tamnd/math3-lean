/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.GroupAction.CardCommute
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of A8 Representations of Finite Groups. Each
exercise is a `def` of type `Prop` that carries the label of the book, and next to it a stub with
`sorry` for you to fill in. The solution is in `Math3.Solutions.A8.Ch04CharacterTables`.
-/

universe u

namespace Math3.Exercises.A8

/-- **Exercise (commuting pairs in Lean).** Mathlib proves the count of commuting pairs as
`card_comm_eq_card_conjClasses_mul_card`. Use it to prove the statement below. Here
`Nat.card (ConjClasses G)` is the number $k$ of classes. -/
@[book "exr:ctab-lean-commuting"]
def CtabLeanCommuting : Prop :=
  ∀ (G : Type u) [Group G] [Finite G],
    Nat.card {p : G × G // Commute p.1 p.2} = Nat.card (ConjClasses G) * Nat.card G

/-- Replace `sorry` by your proof. -/
theorem ctabLeanCommuting : CtabLeanCommuting.{u} := by
  sorry

end Math3.Exercises.A8
