/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Math3.Core

/-!
# C6 Signal Processing, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of C6 Signal Processing. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C6.Ch05ZTransform`.
-/

namespace Math3.Exercises.C6

/-- **Exercise (a factor of the spectrum in Lean).** Prove in Lean that
`5 + 4 cos x = |2 + e^{ix}|^2` for real `x`. Use `Complex.sq_norm` and `Complex.normSq_apply`. -/
@[book "exr:ztrf-lean"]
def ZtrfLean : Prop :=
  ∀ x : ℝ, 5 + 4 * Real.cos x = ‖(2 : ℂ) + Complex.exp (x * Complex.I)‖ ^ 2

/-- Replace `sorry` by your proof. -/
theorem ztrfLean : ZtrfLean := by
  sorry

end Math3.Exercises.C6
