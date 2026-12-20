/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Math3.Exercises.N4.Ch05VariableCoefficients

/-!
# N4 Ordinary Differential Equations, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of N4 Ordinary Differential Equations, stated in
`Math3.Exercises.N4.Ch05VariableCoefficients`. The proof here is complete.
-/

namespace Math3.Solutions.N4

open Math3.Exercises.N4

/-- Solution of the exercise `exr:lvar-lean`. `Matrix.det_fin_two_of` expands the determinant to
`e^t · 2e^{2t} - e^{2t} · e^t = e^t e^{2t}`, and `Real.exp_add` writes `e^{3t}` as `e^t e^{2t}`. -/
@[book "exr:lvar-lean"]
theorem lvarLean : LvarLean := by
  intro t
  have h : Real.exp (3 * t) = Real.exp t * Real.exp (2 * t) := by
    rw [← Real.exp_add]
    ring_nf
  rw [Matrix.det_fin_two_of, h]
  ring

end Math3.Solutions.N4
