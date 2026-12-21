/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.MeasureTheory.Integral.CircleAverage
import Math3.Core

/-!
# N5 Complex Analysis, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of N5 Complex Analysis. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N5.Ch08Harmonic`.
-/

namespace Math3.Exercises.N5

open Metric InnerProductSpace

/-- **Exercise (the mean value property in Lean).** Mathlib states the mean value property as
`InnerProductSpace.HarmonicOnNhd.circleAverage_eq`: if `f` is harmonic on a neighbourhood of
`closedBall c |R|`, then `circleAverage f c R = f c`. Use it to prove that for two harmonic
functions `u` and `w` on such a neighbourhood, the circle average of `u - w` is `u c - w c`. -/
@[book "exr:harm-lean"]
def HarmLean : Prop :=
  ∀ (u w : ℂ → ℝ) (c : ℂ) (R : ℝ), HarmonicOnNhd u (closedBall c |R|) →
    HarmonicOnNhd w (closedBall c |R|) → Real.circleAverage (u - w) c R = u c - w c

/-- Replace `sorry` by your proof. -/
theorem harmLean : HarmLean := by
  sorry

end Math3.Exercises.N5
