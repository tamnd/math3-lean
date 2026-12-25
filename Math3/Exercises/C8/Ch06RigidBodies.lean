/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.Star
import Mathlib.LinearAlgebra.UnitaryGroup
import Math3.Core

/-!
# C8 Classical Mechanics, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of C8 Classical Mechanics. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C8.Ch06RigidBodies`.
-/

namespace Math3.Exercises.C8

/-- **Exercise (rotations in Lean).** In Mathlib a rotation is a matrix in
`Matrix.specialOrthogonalGroup`. Prove the three facts below. The last one is the step in the proof
of `prop:rigb-angular-velocity` where `A` stands for `R'`. Useful facts are
`Matrix.mem_orthogonalGroup_iff'` and `Matrix.mem_specialOrthogonalGroup_iff`. -/
@[book "exr:rigb-lean"]
def RigbLean : Prop :=
  (∀ R : Matrix (Fin 3) (Fin 3) ℝ, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ →
    R.transpose * R = 1) ∧
  (∀ R : Matrix (Fin 3) (Fin 3) ℝ, R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ → R.det = 1) ∧
  ∀ R A : Matrix (Fin 3) (Fin 3) ℝ, A.transpose * R + R.transpose * A = 0 →
    (R.transpose * A).transpose = -(R.transpose * A)

/-- Replace `sorry` by your proof. -/
theorem rigbLean : RigbLean := by
  sorry

end Math3.Exercises.C8
