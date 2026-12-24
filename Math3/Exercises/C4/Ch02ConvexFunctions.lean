/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Math3.Core

/-!
# C4 Optimization, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of C4 Optimization. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C4.Ch02ConvexFunctions`.
-/

namespace Math3.Exercises.C4

/-- **Exercise (a convex function in Lean).** Prove in Lean, with Mathlib, that
`x ↦ x² + |x|` is convex on `ℝ`. Use `Even.convexOn_pow`, `convexOn_univ_norm` and
`ConvexOn.add`. -/
@[book "exr:cvxf-lean-convex"]
def CvxfLeanConvex : Prop :=
  ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2 + ‖x‖)

/-- Replace `sorry` by your proof. -/
theorem cvxfLeanConvex : CvxfLeanConvex := by
  sorry

end Math3.Exercises.C4
