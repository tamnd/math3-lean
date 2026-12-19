/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Math3.Core

/-!
# N2 Multivariable Calculus, Chapter 1: exercises

The Lean form of the exercises of Chapter 1 of N2 Multivariable Calculus. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.N2.Ch01Rn`.
-/

namespace Math3.Exercises.N2

/-- **Exercise (the triangle inequality in Lean).** In `EuclideanSpace ℝ (Fin 3)`, prove the
triangle inequality `‖x + y‖ ≤ ‖x‖ + ‖y‖`. Then prove the reverse triangle inequality
`|‖x‖ - ‖y‖| ≤ ‖x - y‖` there. -/
@[book "exr:rn-triangle-lean"]
def RnTriangleLean : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin 3), ‖x + y‖ ≤ ‖x‖ + ‖y‖ ∧ |‖x‖ - ‖y‖| ≤ ‖x - y‖

/-- Replace `sorry` by your proof. -/
theorem rnTriangleLean : RnTriangleLean := by
  sorry

end Math3.Exercises.N2
