/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Math3.Core

/-!
# N2 Multivariable Calculus, Chapter 3: exercises

The Lean form of the exercises of Chapter 3 of N2 Multivariable Calculus. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.N2.Ch03Curves`.
-/

namespace Math3.Exercises.N2

/-- **Exercise (the velocity of the circle in Lean).** In `ℝ × ℝ`, prove that the curve
`t ↦ (cos t, sin t)` has the derivative `(-sin t, cos t)` at each `t`. Then prove that
`(-sin t)^2 + (cos t)^2 = 1`, so that the Euclidean speed is `1`. -/
@[book "exr:cur-circle-lean"]
def CurCircleLean : Prop :=
  ∀ t : ℝ, HasDerivAt (fun s => (Real.cos s, Real.sin s)) (-Real.sin t, Real.cos t) t ∧
    (-Real.sin t) ^ 2 + Real.cos t ^ 2 = 1

/-- Replace `sorry` by your proof. -/
theorem curCircleLean : CurCircleLean := by
  sorry

end Math3.Exercises.N2
