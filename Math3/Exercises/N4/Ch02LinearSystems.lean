/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Math3.Core

/-!
# N4 Ordinary Differential Equations, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of N4 Ordinary Differential Equations. The exercise
is a `def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry`
for you to fill in. The solution is in `Math3.Solutions.N4.Ch02LinearSystems`.
-/

namespace Math3.Exercises.N4

/-- **Exercise (the matrix exponential in Lean).** The exponential of a matrix is
`NormedSpace.exp`. Prove in Lean that the exponential of the zero `2 × 2` matrix is the identity,
that the exponential of a diagonal matrix is the diagonal matrix of the exponentials, and that
`e^{diag(a, b)} = diag(e^a, e^b)` with `Real.exp`. -/
@[book "exr:lsys-lean"]
def LsysLean : Prop :=
  NormedSpace.exp (0 : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
    (∀ v : Fin 2 → ℝ,
      NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (NormedSpace.exp v)) ∧
    ∀ a b : ℝ,
      NormedSpace.exp (Matrix.diagonal ![a, b]) = Matrix.diagonal ![Real.exp a, Real.exp b]

/-- Replace `sorry` by your proof. -/
theorem lsysLean : LsysLean := by
  sorry

end Math3.Exercises.N4
