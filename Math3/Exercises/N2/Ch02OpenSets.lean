/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.ProperSpace
import Math3.Core

/-!
# N2 Multivariable Calculus, Chapter 2: exercises

The Lean form of the exercises of Chapter 2 of N2 Multivariable Calculus. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.N2.Ch02OpenSets`.
-/

namespace Math3.Exercises.N2

/-- **Exercise (compact sets in Lean).** In `EuclideanSpace ℝ (Fin 2)`, prove that each closed
ball `Metric.closedBall a r` is compact. Then prove that each closed and bounded set of this space
is compact, as in the theorem of Heine and Borel. -/
@[book "exr:top-compact-lean"]
def TopCompactLean : Prop :=
  (∀ (a : EuclideanSpace ℝ (Fin 2)) (r : ℝ), IsCompact (Metric.closedBall a r)) ∧
    ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsClosed K → Bornology.IsBounded K → IsCompact K

/-- Replace `sorry` by your proof. -/
theorem topCompactLean : TopCompactLean := by
  sorry

end Math3.Exercises.N2
