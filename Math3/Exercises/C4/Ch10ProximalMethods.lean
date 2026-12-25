/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Math3.Core

/-!
# C4 Optimization, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of C4 Optimization. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C4.Ch10ProximalMethods`.
-/

namespace Math3.Exercises.C4

/-- **Exercise (the projection onto an interval in Lean).**
The projection onto `[a, b]` is nonexpansive.
Prove it in Lean with `Set.coe_projIcc`, `abs_le` and cases on `le_total`. -/
@[book "exr:prox-lean-projicc"]
def ProxLeanProjicc : Prop :=
  ∀ (a b : ℝ) (h : a ≤ b) (x y : ℝ),
    |(Set.projIcc a b h x : ℝ) - Set.projIcc a b h y| ≤ |x - y|

/-- Replace `sorry` by your proof. -/
theorem proxLeanProjicc : ProxLeanProjicc := by
  sorry

end Math3.Exercises.C4
