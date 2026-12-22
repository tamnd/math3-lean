/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F7.Ch10Universes
import Math3.Core

/-!
# F7 Type Theory, Chapter 10: exercises

The Lean form of the Lean exercises of Chapter 10 of F7 Type Theory. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solutions are in `Math3.Solutions.F7.Ch10Universes`.
-/

namespace Math3.Exercises.F7

open Math3.F7

/-- **Exercise (Prop and Type in Lean).** Check `example : (∀ p : Prop, p → p) = (∀ p : Prop, p → p)
:= rfl` and `#check (∀ α : Type, α → α)`. Explain why the first is an equation between terms of
`Prop`, and why the type in the second is not in `Type`.

In Lean: the check of the second is a type in `Type 1` equal to `∀ α : Type, α → α`, and the first
is the equation together with a proposition equal to `∀ p : Prop, p → p`. -/
@[book "exr:univ-lean-prop"]
def UnivLeanProp : Prop :=
  (∀ p : Prop, p → p) = (∀ p : Prop, p → p) ∧ (∃ q : Prop, q = ∀ p : Prop, p → p) ∧
    ∃ T : Type 1, T = ∀ α : Type, α → α

/-- Replace `sorry` by your proof. -/
theorem univLeanProp : UnivLeanProp := by
  sorry

/-- **Exercise (lifting and irrelevance in Lean).** The declaration `example (α : Type) : Type 1 :=
α` fails. Repair it with `ULift`, and prove `∀ (p : Prop) (h₁ h₂ : p), h₁ = h₂` once with
`proof_irrel` and once with `rfl`.

In Lean: the repair is a type `β : Type 1` for each `α : Type` with maps `up` and `down` that undo
each other, and the statement on proofs is given once. -/
@[book "exr:univ-lean-lift"]
def UnivLeanLift : Prop :=
  (∀ α : Type, ∃ (β : Type 1) (up : α → β) (down : β → α),
      (∀ a, down (up a) = a) ∧ ∀ b, up (down b) = b) ∧
    ∀ (p : Prop) (h₁ h₂ : p), h₁ = h₂

/-- Replace `sorry` by your proof. -/
theorem univLeanLift : UnivLeanLift := by
  sorry

end Math3.Exercises.F7
