/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Math3.Core

/-!
# G12 Lie Groups, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of G12 Lie Groups. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G12.Ch05HaarMeasure`.
-/

namespace Math3.Exercises.G12

open MeasureTheory Set

/-- **Exercise (the measure `dx/x` in Lean).** Prove in Lean that `dx/x` on the positive numbers
is invariant under multiplication by `c > 0`. -/
@[book "exr:lhaa-lean"]
def LhaaLean : Prop :=
  ∀ (f : ℝ → ℝ) (c : ℝ), 0 < c → ∫ x in Ioi 0, f (c * x) * x⁻¹ = ∫ x in Ioi 0, f x * x⁻¹

/-- Replace `sorry` by your proof. -/
theorem lhaaLean : LhaaLean := by
  sorry

end Math3.Exercises.G12
