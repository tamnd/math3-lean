/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.SymplecticGroup
import Math3.Core

/-!
# C8 Classical Mechanics, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of C8 Classical Mechanics. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C8.Ch08CanonicalTransformations`.
-/

namespace Math3.Exercises.C8

open Matrix

/-- **Exercise (the matrix `J` in Lean).** Prove `J² = -I` and `Jᵀ = -J` in Lean. Mathlib's
`Matrix.J` is `-J` in our notation, and the two facts do not depend on this sign. -/
@[book "exr:cano-lean"]
def CanoLean : Prop :=
  Matrix.J (Fin 2) ℝ * Matrix.J (Fin 2) ℝ = -1 ∧
    (Matrix.J (Fin 2) ℝ)ᵀ = -Matrix.J (Fin 2) ℝ

/-- Replace `sorry` by your proof. -/
theorem canoLean : CanoLean := by
  sorry

end Math3.Exercises.C8
