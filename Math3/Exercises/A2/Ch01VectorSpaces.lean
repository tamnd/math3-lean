/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.ZMod.Basic
import Math3.Core

/-!
# A2 Advanced Linear Algebra, Chapter 1: exercises

The Lean form of the exercises of Chapter 1 of A2 Advanced Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.A2.Ch01VectorSpaces`.
-/

namespace Math3.Exercises.A2

/-- **Exercise (the field `𝔽_5` in Lean).** In Lean with Mathlib, `ZMod 5` is the field `𝔽_5`,
and the tactic `decide` checks a statement about its finitely many elements by computation. Prove
with `decide` that `3 · 2 = 1` and `3 + 4 = 2` in `ZMod 5`, that every nonzero element of
`ZMod 5` has an inverse, that some nonzero element of `ZMod 4` has none, and that `a^5 = a` for
every `a` in `ZMod 5`. -/
@[book "exr:fld-lean-zmod5"]
def FldLeanZmod5 : Prop :=
  (3 * 2 : ZMod 5) = 1 ∧ (3 + 4 : ZMod 5) = 2 ∧ (∀ a : ZMod 5, a ≠ 0 → ∃ b, a * b = 1) ∧
    (∃ a : ZMod 4, a ≠ 0 ∧ ∀ b, a * b ≠ 1) ∧ ∀ a : ZMod 5, a ^ 5 = a

/-- Replace `sorry` by your proof. -/
theorem fldLeanZmod5 : FldLeanZmod5 := by
  sorry

end Math3.Exercises.A2
