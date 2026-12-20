/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Math3.Core

/-!
# G3 Curves and Surfaces, Chapter 6: exercises

The Lean form of the exercises of Chapter 6 of G3 Curves and Surfaces. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.G3.Ch06GaussCurvature`.
-/

namespace Math3.Exercises.G3

open Real Matrix

/-- **Exercise (the parallel factor in Lean).** The factor `1 - 2Ht + Kt^2` of a parallel surface is
the determinant of `I - tW`, and the principal curvatures are `H ± √(H^2 - K)`. Prove the matrix
identity and the product of the two roots. The lemmas `Matrix.det_fin_two`, `Matrix.trace_fin_two`,
`Matrix.det_fin_two_of` and `Real.sq_sqrt` help. -/
@[book "exr:gcv-lean"]
def GcvLean : Prop :=
  ∀ a b c d t H K : ℝ, K ≤ H ^ 2 →
    det (1 - t • !![a, b; c, d])
        = 1 - t * trace !![a, b; c, d] + t ^ 2 * det !![a, b; c, d] ∧
      (H + √(H ^ 2 - K)) * (H - √(H ^ 2 - K)) = K

/-- Replace `sorry` by your proof. -/
theorem gcvLean : GcvLean := by
  sorry

end Math3.Exercises.G3
