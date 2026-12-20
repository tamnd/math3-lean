/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Math3.Core

/-!
# N4 Ordinary Differential Equations, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of N4 Ordinary Differential Equations. The exercise
is a `def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry`
for you to fill in. The solution is in `Math3.Solutions.N4.Ch05VariableCoefficients`.
-/

namespace Math3.Exercises.N4

/-- **Exercise (variable coefficients in Lean).** `!![a, b; c, d]` is the `2 × 2` matrix with the
rows `a, b` and `c, d`, and `Matrix.det` is its determinant. Prove in Lean that the Wronskian of
`e^t` and `e^{2t}` is `e^{3t}` for all real `t`. -/
@[book "exr:lvar-lean"]
def LvarLean : Prop :=
  ∀ t : ℝ,
    Matrix.det !![Real.exp t, Real.exp (2 * t); Real.exp t, 2 * Real.exp (2 * t)] =
      Real.exp (3 * t)

/-- Replace `sorry` by your proof. -/
theorem lvarLean : LvarLean := by
  sorry

end Math3.Exercises.N4
