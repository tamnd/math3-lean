/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of G5 Algebraic Topology. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you
to fill in. The solution is in `Math3.Solutions.G5.Ch11PoincareDuality`.
-/

namespace Math3.Exercises.G5

/-- **Exercise (the intersection form of the torus in Lean).** Prove in Lean that the matrix of
the intersection form of the torus has determinant $1$. Use `Matrix.det_fin_two_of`. -/
@[book "exr:pdual-lean-det"]
def PdualLeanDet : Prop :=
  Matrix.det !![(0 : ℤ), 1; -1, 0] = 1

/-- Replace `sorry` by your proof. -/
theorem pdualLeanDet : PdualLeanDet := by
  sorry

end Math3.Exercises.G5
