/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Separation.Hausdorff
import Math3.Core

/-!
# G1 Topology, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of G1 Topology. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.G1.Ch05Compact`.
-/

namespace Math3.Exercises.G1

/-- **Exercise (compact sets in Lean).** In Mathlib, `IsCompact s` says that `s` is compact,
`CompactSpace X` says that the space `X` is compact, and `T2Space X` says that `X` is a Hausdorff
space. Prove in Lean that a closed subset of a compact space is compact, and that a compact subset
of a Hausdorff space is closed. -/
@[book "exr:tcpt-lean"]
def TcptLean : Prop :=
  (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (s : Set X), IsClosed s → IsCompact s) ∧
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] (s : Set X), IsCompact s → IsClosed s

/-- Replace `sorry` by your proof. -/
theorem tcptLean : TcptLean := by
  sorry

end Math3.Exercises.G1
