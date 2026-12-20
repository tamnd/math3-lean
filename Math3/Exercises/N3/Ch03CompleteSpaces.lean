/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UniformSpace.Cauchy
import Math3.Core

/-!
# N3 Real Analysis, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of N3 Real Analysis. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.N3.Ch03CompleteSpaces`.
-/

namespace Math3.Exercises.N3

/-- **Exercise (complete sets in Lean).** In Mathlib, `CompleteSpace X` says that each Cauchy
sequence of `X` converges, and `IsComplete s` says the same for a set `s`. Prove in Lean that a
closed set `s` of a complete metric space is complete, with `IsClosed.isComplete`, and that the
subtype of `s` is a complete space, with `IsClosed.completeSpace_coe`. Then show that `Set.Icc (0 :
ℝ) 1` is complete. -/
@[book "exr:cmpl-closed-lean"]
def CmplClosedLean : Prop :=
  (∀ (X : Type) [MetricSpace X] [CompleteSpace X] (s : Set X), IsClosed s →
      IsComplete s ∧ CompleteSpace s) ∧
    IsComplete (Set.Icc (0 : ℝ) 1)

/-- Replace `sorry` by your proof. -/
theorem cmplClosedLean : CmplClosedLean := by
  sorry

end Math3.Exercises.N3
