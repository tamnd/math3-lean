/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Math3.Core

/-!
# C5 Data Analysis, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of C5 Data Analysis. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.C5.Ch01DataMatrices`.
-/

namespace Math3.Exercises.C5

open Matrix

/-- **Exercise (the Gram matrix in Lean).** Prove in Lean, with Mathlib, that `Xᵀ X` is positive
semidefinite for every real matrix `X`. Use `Matrix.posSemidef_conjTranspose_mul_self`. -/
@[book "exr:dmx-lean"]
def DmxLean : Prop :=
  ∀ {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ), (Xᵀ * X).PosSemidef

/-- Replace `sorry` by your proof. -/
theorem dmxLean : DmxLean := by
  sorry

end Math3.Exercises.C5
