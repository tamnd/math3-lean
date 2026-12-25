/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.LocalExtr
import Math3.Core

/-!
# C4 Optimization, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of C4 Optimization. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C4.Ch12Nonconvex`.
-/

namespace Math3.Exercises.C4

/-- **Exercise (a critical point of the cube in Lean).**
The function `x³` has a critical point at `0`
that is not a local minimizer. Prove it in Lean: `simp` computes the derivative, and for the
second part take the point `-ε/2` in the ball given by `Metric.eventually_nhds_iff`. -/
@[book "exr:ncvx-lean-cubic"]
def NcvxLeanCubic : Prop :=
  deriv (fun x : ℝ => x ^ 3) 0 = 0 ∧ ¬ IsLocalMin (fun x : ℝ => x ^ 3) 0

/-- Replace `sorry` by your proof. -/
theorem ncvxLeanCubic : NcvxLeanCubic := by
  sorry

end Math3.Exercises.C4
