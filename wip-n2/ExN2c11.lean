/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Math3.Core

/-!
# N2 Multivariable Calculus, Chapter 11: exercises

The Lean form of the exercises of Chapter 11 of N2 Multivariable Calculus. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.N2.Ch11ChangeOfVariables`.
-/

namespace Math3.Exercises.N2

open MeasureTheory Real

/-- The open unit disc in `ℝ × ℝ`, given by `x ^ 2 + y ^ 2 < 1`. The norm on `ℝ × ℝ` in Mathlib
is the max norm, so the ball of radius 1 there is a square. -/
def covDisc : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1}

/-- **Exercise (the area of the disc in Lean).** Prove that the integral over `ℝ × ℝ` of the
function that is 1 on the disc `covDisc` and 0 elsewhere is `π`, with
`integral_comp_polarCoord_symm`. -/
@[book "exr:cov-disc-lean"]
def CovDiscLean : Prop :=
  ∫ p : ℝ × ℝ, covDisc.indicator (fun _ => (1 : ℝ)) p = π

/-- Replace `sorry` by your proof. -/
theorem covDiscLean : CovDiscLean := by
  sorry

end Math3.Exercises.N2
