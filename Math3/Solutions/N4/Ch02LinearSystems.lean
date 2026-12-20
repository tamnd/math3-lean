/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Math3.Exercises.N4.Ch02LinearSystems

/-!
# N4 Ordinary Differential Equations, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of N4 Ordinary Differential Equations, stated in
`Math3.Exercises.N4.Ch02LinearSystems`. The proof here is complete.
-/

namespace Math3.Solutions.N4

open Math3.Exercises.N4

/-- Solution of the exercise `exr:lsys-lean`. The first part is `NormedSpace.exp_zero` and the
second is `Matrix.exp_diagonal`. For the third, the exponential of a function is the function of
the exponentials (`Pi.exp_def`), and `Real.exp_eq_exp_ℝ` turns `NormedSpace.exp` on `ℝ` into
`Real.exp`; the two vectors then agree at each of the two indices. -/
@[book "exr:lsys-lean"]
theorem lsysLean : LsysLean := by
  refine ⟨NormedSpace.exp_zero, fun v => Matrix.exp_diagonal v, fun a b => ?_⟩
  rw [Matrix.exp_diagonal, Pi.exp_def, Real.exp_eq_exp_ℝ]
  congr 1
  funext i
  fin_cases i <;> rfl

end Math3.Solutions.N4
