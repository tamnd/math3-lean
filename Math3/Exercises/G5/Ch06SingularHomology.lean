/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of G5 Algebraic Topology. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you
to fill in. The solution is in `Math3.Solutions.G5.Ch06SingularHomology`.
-/

namespace Math3.Exercises.G5

/-- The matrix $D_1$ of the boundary of the triangle $[0, 1, 2]$. Its rows are the vertices $0$,
$1$, $2$ and its columns the edges $[0, 1]$, $[0, 2]$, $[1, 2]$. -/
def triangleD1 : Matrix (Fin 3) (Fin 3) ℤ := !![-1, -1, 0; 1, 0, -1; 0, 1, 1]

/-- The column $D_2$, which is $\partial [0, 1, 2] = [1, 2] - [0, 2] + [0, 1]$. -/
def triangleD2 : Matrix (Fin 3) (Fin 1) ℤ := !![1; -1; 1]

/-- **Exercise (the boundary of the triangle in Lean).** Prove in Lean that $D_1 D_2 = 0$ for the
boundary of the triangle $[0, 1, 2]$, with the matrices `triangleD1` and `triangleD2`. -/
@[book "exr:shom-lean-triangle"]
def ShomLeanTriangle : Prop :=
  triangleD1 * triangleD2 = 0

/-- Replace `sorry` by your proof. -/
theorem shomLeanTriangle : ShomLeanTriangle := by
  sorry

end Math3.Exercises.G5
