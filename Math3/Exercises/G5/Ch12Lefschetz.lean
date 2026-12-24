/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of G5 Algebraic Topology. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you
to fill in. The solution is in `Math3.Solutions.G5.Ch12Lefschetz`.
-/

namespace Math3.Exercises.G5

/-- **Exercise (the cat map in Lean).** For the cat map, $\det(I - A) = -1$. Prove this in Lean
with `Matrix.det_fin_two` and `simp`. -/
@[book "exr:lef-lean-cat"]
def LefLeanCat : Prop :=
  Matrix.det ((1 : Matrix (Fin 2) (Fin 2) ℤ) - !![2, 1; 1, 1]) = -1

/-- Replace `sorry` by your proof. -/
theorem lefLeanCat : LefLeanCat := by
  sorry

end Math3.Exercises.G5
