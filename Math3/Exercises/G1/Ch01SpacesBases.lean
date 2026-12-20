/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Closure
import Mathlib.Topology.Neighborhoods
import Math3.Core

/-!
# G1 Topology, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of G1 Topology. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.G1.Ch01SpacesBases`.
-/

namespace Math3.Exercises.G1

/-- **Exercise (open sets and closure in Lean).** In Mathlib, `IsOpen s` says that `s` is open,
`nhds x` is the family of the neighbourhoods of `x`, and `closure s` is the closure. Prove in Lean
that a set is open exactly when it is a neighbourhood of each of its points, and that the closure of
`A ∪ B` is `closure A ∪ closure B`. -/
@[book "exr:tsp-lean"]
def TspLean : Prop :=
  (∀ (X : Type) [TopologicalSpace X] (s : Set X), IsOpen s ↔ ∀ x ∈ s, s ∈ nhds x) ∧
    ∀ (X : Type) [TopologicalSpace X] (A B : Set X), closure (A ∪ B) = closure A ∪ closure B

/-- Replace `sorry` by your proof. -/
theorem tspLean : TspLean := by
  sorry

end Math3.Exercises.G1
