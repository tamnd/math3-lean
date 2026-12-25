/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic.Linarith
import Math3.Core

/-!
# C8 Classical Mechanics, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of C8 Classical Mechanics. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C8.Ch07HamiltonianMechanics`.
-/

namespace Math3.Exercises.C8

open Matrix

/-- **Exercise (the determinant of a symplectic matrix in Lean).** In Mathlib the group
`Matrix.symplecticGroup` consists of the matrices `A` with `A J Aᵀ = J`. Prove in Lean that the
determinant of such a real matrix is a unit. For `2 × 2` matrices with `Aᵀ J A = J`, prove that the
determinant is `1`. -/
@[book "exr:hmec-lean"]
def HmecLean : Prop :=
  (∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix (n ⊕ n) (n ⊕ n) ℝ),
    A ∈ symplecticGroup n ℝ → IsUnit A.det) ∧
  ∀ a b c d : ℝ,
    !![a, b; c, d]ᵀ * !![0, 1; -1, 0] * !![a, b; c, d] = !![0, 1; -1, 0] →
      a * d - b * c = 1

/-- Replace `sorry` by your proof. -/
theorem hmecLean : HmecLean := by
  sorry

end Math3.Exercises.C8
