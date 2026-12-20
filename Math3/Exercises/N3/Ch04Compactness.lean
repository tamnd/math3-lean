/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Math3.Core

/-!
# N3 Real Analysis, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of N3 Real Analysis. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.N3.Ch04Compactness`.
-/

namespace Math3.Exercises.N3

/-- **Exercise (compact sets in Lean).** In Mathlib, `IsCompact s` says that each open cover of the
set `s` has a finite subcover, and `Bornology.IsBounded s` says that `s` is bounded. Prove in Lean
that `Set.Icc (0 : ℝ) 1` is compact, with `isCompact_Icc`. Then show that a compact set of a metric
space is closed and bounded, with `IsCompact.isClosed` and `IsCompact.isBounded`, and that a closed
bounded set of `ℝ` is compact, with `Metric.isCompact_of_isClosed_isBounded`. -/
@[book "exr:cpt-compact-lean"]
def CptCompactLean : Prop :=
  IsCompact (Set.Icc (0 : ℝ) 1) ∧
    (∀ (X : Type) [MetricSpace X] (s : Set X), IsCompact s →
      IsClosed s ∧ Bornology.IsBounded s) ∧
    ∀ s : Set ℝ, IsClosed s → Bornology.IsBounded s → IsCompact s

/-- Replace `sorry` by your proof. -/
theorem cptCompactLean : CptCompactLean := by
  sorry

end Math3.Exercises.N3
