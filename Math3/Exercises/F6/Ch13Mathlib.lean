/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Category.Preorder
import Math3.Core

/-!
# F6 Category Theory, Chapter 13: exercises

The Lean form of the Lean exercise of Chapter 13 of F6 Category Theory. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F6.Ch13Mathlib`.
-/

namespace Math3.Exercises.F6

open CategoryTheory

/-- **Exercise (a functor from a monotone map).** Prove that `n ↦ 2 * n` is monotone on `ℕ`,
and that the functor `ℕ ⥤ ℕ` that `Monotone.functor` builds from this proof sends `3` to
`6`. -/
@[book "exr:ctml-lean"]
def CtmlLean : Prop :=
  ∃ h : Monotone (fun n : ℕ => 2 * n), (Monotone.functor h).obj 3 = 6

/-- Replace `sorry` by your proof. -/
theorem ctmlLean : CtmlLean := by
  sorry

end Math3.Exercises.F6
