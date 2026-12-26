/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of C3 Numerical Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.C3.Ch08SparseDirect`.
-/

namespace Math3.Exercises.C3

/-- The 5-point matrix of the 3 by 3 grid, with the points numbered row by row from 0. -/
def gridA : Matrix (Fin 9) (Fin 9) ℤ := fun i j =>
  if i = j then 4
  else if (i.val / 3 = j.val / 3 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val))
      ∨ i.val + 3 = j.val ∨ j.val + 3 = i.val then -1
  else 0

/-- **Exercise (the 5-point matrix of a small grid).** In Lean with Mathlib, define the 5-point
matrix of the $3 \times 3$ grid as `gridA : Matrix (Fin 9) (Fin 9) ℤ`, with the points numbered
row by row from 0. Prove that it has exactly 33 nonzero entries and that it is symmetric. -/
@[book "exr:spm-lean-count"]
def SpmLeanCount : Prop :=
  (Finset.univ.filter (fun p : Fin 9 × Fin 9 => gridA p.1 p.2 ≠ 0)).card = 33 ∧ gridA.IsSymm

/-- Replace `sorry` by your proof. -/
theorem spmLeanCount : SpmLeanCount := by
  sorry

end Math3.Exercises.C3
