/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Matrix.PosDef
import Math3.Core

/-!
# C8 Classical Mechanics, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of C8 Classical Mechanics. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C8.Ch04SmallOscillations`.
-/

namespace Math3.Exercises.C8

open Matrix

/-- **Exercise (positive frequencies in Lean).** Prove in Lean that a positive definite matrix has
positive eigenvalues, and that all `λ` with `U₀ x = λ T₀ x`, `x ≠ 0`, are positive when `T₀` and
`U₀` are positive definite. Useful facts are `Matrix.PosDef.eigenvalues_pos` and
`Matrix.PosDef.dotProduct_mulVec_pos`. -/
@[book "exr:sosc-lean"]
def SoscLean : Prop :=
  (∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.PosDef) (i : n),
    0 < hA.isHermitian.eigenvalues i) ∧
  ∀ {n : Type*} [Fintype n] (T U : Matrix n n ℝ), T.PosDef → U.PosDef →
    ∀ x : n → ℝ, x ≠ 0 → ∀ c : ℝ, U *ᵥ x = c • (T *ᵥ x) → 0 < c

/-- Replace `sorry` by your proof. -/
theorem soscLean : SoscLean := by
  sorry

end Math3.Exercises.C8
