/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Notation
import Math3.Core

/-!
# A2 Advanced Linear Algebra, Chapter 6: exercises

The Lean form of the exercises of Chapter 6 of A2 Advanced Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.A2.Ch06Jordan`.
-/

namespace Math3.Exercises.A2

/-- The nilpotent block `J_3(0)` over `ℚ`. -/
def jorN3 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 1, 0; 0, 0, 1; 0, 0, 0]

/-- **Exercise (the index of a nilpotent block).** In Lean with Mathlib, let
`N3 : Matrix (Fin 3) (Fin 3) ℚ` be the nilpotent block `J_3(0)`, written as
`!![0, 1, 0; 0, 0, 1; 0, 0, 0]`. Prove that `N3 ^ 3 = 0 ∧ N3 ^ 2 ≠ 0`. This says that the index
of nilpotency of `J_3(0)` is `3`. -/
@[book "exr:jor-lean"]
def JorLean : Prop :=
  jorN3 ^ 3 = 0 ∧ jorN3 ^ 2 ≠ 0

/-- Replace `sorry` by your proof. -/
theorem jorLean : JorLean := by
  sorry

end Math3.Exercises.A2
