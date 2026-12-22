/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Math3.Core

/-!
# C5 Data Analysis, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of C5 Data Analysis. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.C5.Ch05Classification`.
-/

namespace Math3.Exercises.C5

/-- **Exercise (the logistic function in Lean).** In Lean with Mathlib, prove that the logistic
function satisfies `σ(-x) = 1 - σ(x)`. Mathlib defines `Real.sigmoid x = (1 + exp (-x))⁻¹`. -/
@[book "exr:clf-lean-sigmoid"]
def ClfLeanSigmoid : Prop :=
  ∀ x : ℝ, Real.sigmoid (-x) = 1 - Real.sigmoid x

/-- Replace `sorry` by your proof. -/
theorem clfLeanSigmoid : ClfLeanSigmoid := by
  sorry

end Math3.Exercises.C5
