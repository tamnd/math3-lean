/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Math3.Core

/-!
# G3 Curves and Surfaces, Chapter 5: exercises

The Lean form of the exercises of Chapter 5 of G3 Curves and Surfaces. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.G3.Ch05GaussMap`.
-/

namespace Math3.Exercises.G3

open Real Matrix

/-- **Exercise (principal curvatures in Lean).** The principal curvatures are real because the
discriminant of a symmetric `2 × 2` matrix is not negative. By Euler's formula, the normal
curvatures in two orthogonal directions add up to `k₁ + k₂`. Prove both facts. The lemmas
`Matrix.trace_fin_two_of`, `Matrix.det_fin_two_of`, `Real.cos_add_pi_div_two` and
`Real.sin_add_pi_div_two` help. -/
@[book "exr:gmap-lean"]
def GmapLean : Prop :=
  ∀ a b c k₁ k₂ θ : ℝ,
    0 ≤ (trace !![a, b; b, c]) ^ 2 - 4 * det !![a, b; b, c] ∧
      (k₁ * cos θ ^ 2 + k₂ * sin θ ^ 2)
        + (k₁ * cos (θ + π / 2) ^ 2 + k₂ * sin (θ + π / 2) ^ 2) = k₁ + k₂

/-- Replace `sorry` by your proof. -/
theorem gmapLean : GmapLean := by
  sorry

end Math3.Exercises.G3
