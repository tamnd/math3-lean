/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Sequences
import Math3.Core

/-!
# N3 Real Analysis, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of N3 Real Analysis. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.N3.Ch02OpenClosed`.
-/

namespace Math3.Exercises.N3

/-- **Exercise (closed sets in Lean).** In Mathlib, `IsClosed s` says that a set `s` of a metric
space is closed, and `Filter.Tendsto x Filter.atTop (nhds a)` says that the sequence `x` converges
to `a`. Prove in Lean that `Metric.closedBall a r` is closed, and that if `x n ∈ s` for all `n` and
`x` converges to `a`, with `s` closed, then `a ∈ s`. -/
@[book "exr:mtop-closed-lean"]
def MtopClosedLean : Prop :=
  ∀ (X : Type) [MetricSpace X],
    (∀ (a : X) (r : ℝ), IsClosed (Metric.closedBall a r)) ∧
    ∀ (s : Set X) (x : ℕ → X) (a : X), IsClosed s → (∀ n, x n ∈ s) →
      Filter.Tendsto x Filter.atTop (nhds a) → a ∈ s

/-- Replace `sorry` by your proof. -/
theorem mtopClosedLean : MtopClosedLean := by
  sorry

end Math3.Exercises.N3
