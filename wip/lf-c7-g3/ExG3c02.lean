/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Math3.Core

/-!
# G3 Curves and Surfaces, Chapter 2: exercises

The Lean form of the exercises of Chapter 2 of G3 Curves and Surfaces. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.G3.Ch02GlobalPlaneCurves`.
-/

namespace Math3.Exercises.G3

open Real

/-- **Exercise (the circle closes).** The circle with `κ_s = 1` closes after the arc length `2π`,
and its total curvature is `2π`. In Mathlib, `∫ s in a..b, f s` is the integral of `f` over
`[a, b]`, and `Real.pi` is `π`. Prove the three integrals behind this statement. -/
@[book "exr:gpc-lean"]
def GpcLean : Prop :=
  (∫ s in (0 : ℝ)..2 * π, cos s) = 0 ∧ (∫ s in (0 : ℝ)..2 * π, sin s) = 0 ∧
    (∫ _ in (0 : ℝ)..2 * π, (1 : ℝ)) = 2 * π

/-- Replace `sorry` by your proof. -/
theorem gpcLean : GpcLean := by
  sorry

end Math3.Exercises.G3
