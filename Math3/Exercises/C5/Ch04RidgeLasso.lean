/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Math3.Core

/-!
# C5 Data Analysis, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of C5 Data Analysis. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.C5.Ch04RidgeLasso`.
-/

namespace Math3.Exercises.C5

open Matrix

/-- **Exercise (ridge in Lean).** Prove in Lean, with Mathlib, that `Xᵀ X + t I` is positive
definite for every real matrix `X` and every `t > 0`. So the ridge estimator exists. -/
@[book "exr:rgl-lean"]
def RglLean : Prop :=
  ∀ (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (t : ℝ), 0 < t →
    (Xᵀ * X + t • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef

/-- Replace `sorry` by your proof. -/
theorem rglLean : RglLean := by
  sorry

end Math3.Exercises.C5
