/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Math3.Core

/-!
# G3 Curves and Surfaces, Chapter 4: exercises

The Lean form of the exercises of Chapter 4 of G3 Curves and Surfaces. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.G3.Ch04FirstFundamentalForm`.
-/

namespace Math3.Exercises.G3

open Real Matrix

/-- **Exercise (the coefficients in Lean).** The determinant of the matrix of `E`, `F`, `G` is the
squared length of `x_u × x_v`, written in coordinates. The coefficient `E` of the catenoid equals
that of the helicoid. Prove both facts. The lemmas `Matrix.det_fin_two_of`, `Fin.sum_univ_three` and
`Real.cosh_sq` help. -/
@[book "exr:ffm-lean"]
def FfmLean : Prop :=
  ∀ (a b : Fin 3 → ℝ) (u v : ℝ),
    !![a ⬝ᵥ a, a ⬝ᵥ b; a ⬝ᵥ b, b ⬝ᵥ b].det
        = (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
          (a 0 * b 1 - a 1 * b 0) ^ 2 ∧
      (-(cosh v * sin u)) ^ 2 + (cosh v * cos u) ^ 2
        = (-(sinh v * sin u)) ^ 2 + (sinh v * cos u) ^ 2 + 1

/-- Replace `sorry` by your proof. -/
theorem ffmLean : FfmLean := by
  sorry

end Math3.Exercises.G3
