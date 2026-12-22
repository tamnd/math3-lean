/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F7.Ch05SystemF
import Math3.Core

/-!
# F7 Type Theory, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of F7 Type Theory. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.F7.Ch05SystemF`.
-/

namespace Math3.Exercises.F7

open Math3.F7

/-- **Exercise (the connectives in Lean).** In the style of the section on second-order logic,
define in Lean `ImpOr (A B : Prop) : Prop` and `ImpEx {α : Type} (P : α → Prop) : Prop` by the
impredicative definitions of `∨` and `∃`, prove `ImpOr A B ↔ A ∨ B` and `ImpEx P ↔ ∃ a, P a`, and
check with `#print axioms` that the proofs use no axiom.

In Lean: the two definitions are written out, `ImpOr A B` as `∀ C : Prop, (A → C) → (B → C) → C` and
`ImpEx P` as `∀ C : Prop, (∀ a, P a → C) → C`. -/
@[book "exr:sysf-lean-connectives"]
def SysfLeanConnectives : Prop :=
  (∀ A B : Prop, (∀ C : Prop, (A → C) → (B → C) → C) ↔ A ∨ B) ∧
    ∀ {α : Type} (P : α → Prop), (∀ C : Prop, (∀ a, P a → C) → C) ↔ ∃ a, P a

/-- Replace `sorry` by your proof. -/
theorem sysfLeanConnectives : SysfLeanConnectives := by
  sorry

end Math3.Exercises.F7
