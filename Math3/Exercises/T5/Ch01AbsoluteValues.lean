/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Math3.Core

/-!
# T5 Local Fields, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of T5 Local Fields. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.T5.Ch01AbsoluteValues`.
-/

namespace Math3.Exercises.T5

/-- **Exercise (the rule for triangles in Lean).** In Mathlib the class `IsUltrametricDist X`
says that the metric space `X` satisfies the strong triangle inequality
`dist_triangle_max x y z`. Prove the rule for triangles: if two sides are different, the third
side is the larger of the two. Do not use the lemma `dist_eq_max_of_dist_ne_dist`, which is this
statement. -/
@[book "exr:labs-lean"]
def LabsLean : Prop :=
  ∀ (X : Type) [PseudoMetricSpace X] [IsUltrametricDist X] (x y z : X),
    dist x y ≠ dist y z → dist x z = max (dist x y) (dist y z)

/-- Replace `sorry` by your proof. -/
theorem labsLean : LabsLean := by
  sorry

end Math3.Exercises.T5
