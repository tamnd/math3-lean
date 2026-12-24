/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Math3.Core

/-!
# C4 Optimization, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of C4 Optimization. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C4.Ch08NewtonQuasiNewton`.
-/

namespace Math3.Exercises.C4

/-- **Exercise (a Newton step for a linear function in Lean).** For `f(x) = ax - b` with
`a ≠ 0`, one Newton step for the equation `f(x) = 0` lands on the root `b/a` from every `x`.
Prove it in Lean with `field_simp` and `ring`: `x - (ax - b)/a = b/a`. -/
@[book "exr:qnwt-lean-newton-linear"]
def QnwtLeanNewtonLinear : Prop :=
  ∀ a b x : ℝ, a ≠ 0 → x - (a * x - b) / a = b / a

/-- Replace `sorry` by your proof. -/
theorem qnwtLeanNewtonLinear : QnwtLeanNewtonLinear := by
  sorry

end Math3.Exercises.C4
