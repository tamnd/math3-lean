/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Ring.Int.Defs
import Math3.Core

/-!
# G12 Lie Groups, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of G12 Lie Groups. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G12.Ch12Lattices`.
-/

namespace Math3.Exercises.G12

/-- **Exercise (the equation `x² + y² = 3z²` in Lean).** Prove in Lean that integers with
`x² + y² = 3z²` are all `0`. -/
@[book "exr:mahl-lean"]
def MahlLean : Prop :=
  ∀ x y z : ℤ, x ^ 2 + y ^ 2 = 3 * z ^ 2 → x = 0 ∧ y = 0 ∧ z = 0

/-- Replace `sorry` by your proof. -/
theorem mahlLean : MahlLean := by
  sorry

end Math3.Exercises.G12
