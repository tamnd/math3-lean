/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Math3.Core

/-!
# N4 Ordinary Differential Equations, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of N4 Ordinary Differential Equations. The exercise
is a `def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry`
for you to fill in. The solution is in `Math3.Solutions.N4.Ch11PhasePlane`.
-/

namespace Math3.Exercises.N4

open Real

/-- **Exercise (the phase plane in Lean).** Prove in Lean, with `HasDerivAt` and `ring`, that the
energy `H(x, y) = y²/2 - cos x` of the pendulum has the derivative `0` along each solution of `x' =
y`, `y' = -sin x`, and deduce that it is constant along each solution defined on `ℝ`. -/
@[book "exr:phpl-lean"]
def PhplLean : Prop :=
  ∀ x y : ℝ → ℝ, (∀ t, HasDerivAt x (y t) t) → (∀ t, HasDerivAt y (-sin (x t)) t) →
    (∀ t, HasDerivAt (fun s => y s ^ 2 / 2 - cos (x s)) 0 t) ∧
      ∀ t, y t ^ 2 / 2 - cos (x t) = y 0 ^ 2 / 2 - cos (x 0)

/-- Replace `sorry` by your proof. -/
theorem phplLean : PhplLean := by
  sorry

end Math3.Exercises.N4
