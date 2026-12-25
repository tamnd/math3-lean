/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Math3.Core

/-!
# C4 Optimization, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of C4 Optimization. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C4.Ch09InteriorPoint`.
-/

namespace Math3.Exercises.C4

/-- **Exercise (the barrier of the half-line in Lean).**
The barrier `x ↦ -log x` of `(0, ∞)` is strictly
convex. Prove it in Lean from the strict concavity of the logarithm, `strictConcaveOn_log_Ioi`. -/
@[book "exr:ipm-lean-neg-log"]
def IpmLeanNegLog : Prop :=
  StrictConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => -Real.log x)

/-- Replace `sorry` by your proof. -/
theorem ipmLeanNegLog : IpmLeanNegLog := by
  sorry

end Math3.Exercises.C4
