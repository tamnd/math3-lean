/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Math3.Core

/-!
# N4 Ordinary Differential Equations, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of N4 Ordinary Differential Equations. The exercise
is a `def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry`
for you to fill in. The solution is in `Math3.Solutions.N4.Ch09Linearization`.
-/

namespace Math3.Exercises.N4

open ContinuousLinearMap

/-- **Exercise (linearization in Lean).** The pendulum field without damping is `f(x₁, x₂) = (x₂,
-sin x₁)`. Prove in Lean, with `HasFDerivAt` and `fderiv`, that its derivative at `(0, 0)` is the
linear map `(y₁, y₂) ↦ (y₂, -y₁)`, the map with the matrix `[[0, 1], [-1, 0]]`. The map is `(snd ℝ ℝ
ℝ).prod (-(fst ℝ ℝ ℝ))`. -/
@[book "exr:lzn-lean"]
def LznLean : Prop :=
  HasFDerivAt (fun p : ℝ × ℝ => (p.2, -Real.sin p.1)) ((snd ℝ ℝ ℝ).prod (-(fst ℝ ℝ ℝ)))
      ((0 : ℝ), (0 : ℝ)) ∧
    ∀ y : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => (p.2, -Real.sin p.1)) ((0 : ℝ), (0 : ℝ)) y = (y.2, -y.1)

/-- Replace `sorry` by your proof. -/
theorem lznLean : LznLean := by
  sorry

end Math3.Exercises.N4
