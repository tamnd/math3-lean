/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# C6 Signal Processing, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of C6 Signal Processing. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C6.Ch08ImageProcessing`.
-/

namespace Math3.Exercises.C6

/-- **Exercise (the Gaussian is a product, in Lean).** Prove in Lean that
`e^{-x^2} e^{-y^2} = e^{-(x^2 + y^2)}` for real `x` and `y`. Does this belong to the theorem on
the Gaussian or to its converse? -/
@[book "exr:imgp-lean"]
def ImgpLean : Prop :=
  ∀ x y : ℝ, Real.exp (-x ^ 2) * Real.exp (-y ^ 2) = Real.exp (-(x ^ 2 + y ^ 2))

/-- Replace `sorry` by your proof. -/
theorem imgpLean : ImgpLean := by
  sorry

end Math3.Exercises.C6
