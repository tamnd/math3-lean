/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F7.Ch12Kernel
import Math3.Core

/-!
# F7 Type Theory, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of F7 Type Theory. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.F7.Ch12Kernel`.
-/

namespace Math3.Exercises.F7

open Math3.F7

/-- **Exercise (Diaconescu in Lean).** Write the proof of the theorem of Diaconescu in Lean with
`Classical.choose` and `Classical.choose_spec`, not with `Classical.em`, and check with `#print
axioms` that it depends on `propext`, `Classical.choice` and `Quot.sound`.

In Lean: the check with `#print axioms` is left out, and the exercise is the statement `p ∨ ¬p` for
every proposition `p`. -/
@[book "exr:lkern-diaconescu-lean"]
def LkernDiaconescuLean : Prop :=
  ∀ p : Prop, p ∨ ¬p

/-- Replace `sorry` by your proof. -/
theorem lkernDiaconescuLean : LkernDiaconescuLean := by
  sorry

end Math3.Exercises.F7
