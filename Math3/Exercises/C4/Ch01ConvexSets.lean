/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Basic
import Math3.Core

/-!
# C4 Optimization, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of C4 Optimization. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C4.Ch01ConvexSets`.
-/

namespace Math3.Exercises.C4

/-- **Exercise (the triangle as an intersection of half-planes in Lean).** Prove in Lean, with
Mathlib, that the triangle `x ≥ 0`, `y ≥ 0`, `x + y ≤ 1` is the intersection of three
half-planes, and that it is convex. Use `Convex.inter`, `convex_halfSpace_ge` and
`convex_halfSpace_le`. -/
@[book "exr:cvxs-lean-inter"]
def CvxsLeanInter : Prop :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} =
      {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | 0 ≤ p.2} ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 1} ∧
    Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- Replace `sorry` by your proof. -/
theorem cvxsLeanInter : CvxsLeanInter := by
  sorry

end Math3.Exercises.C4
