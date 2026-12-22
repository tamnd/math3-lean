/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F7.Ch04CutElimination
import Mathlib.Tactic.ITauto
import Math3.Core

/-!
# F7 Type Theory, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of F7 Type Theory. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.F7.Ch04CutElimination`.
-/

namespace Math3.Exercises.F7

open Math3.F7

/-- **Exercise (a proof term in Lean).** In Lean with Mathlib, prove `¬¬(¬¬A → A)` (formula 16 of
the twenty) with `itauto`, and print its axioms. Then write a proof term for it by hand, and check
it with `#print axioms` as well. Run `itauto` on formula 20, `((A → B) → B) → (B → A) → A`, and say
why it fails. -/
@[book "exr:cutel-lean-term"]
def CutelLeanTerm : Prop :=
  ∀ A : Prop, ¬¬(¬¬A → A)

/-- Replace `sorry` by your proof. -/
theorem cutelLeanTerm : CutelLeanTerm := by
  sorry

end Math3.Exercises.F7
