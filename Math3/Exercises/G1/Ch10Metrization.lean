/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Urysohn
import Math3.Core

/-!
# G1 Topology, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of G1 Topology. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.G1.Ch10Metrization`.
-/

namespace Math3.Exercises.G1

/-- **Exercise (metrization in Lean).** In Mathlib, `T3Space X` says that `X` is a regular
`T₀` space, `TopologicalSpace.MetrizableSpace X` says that a metric gives the topology of `X`,
and `ParacompactSpace X` says that each open cover of `X` has a locally finite open refinement.
Prove in Lean three theorems of the chapter: the metrization theorem of Urysohn, the theorem of
Stone for metric spaces and the theorem of Dieudonné. -/
@[book "exr:metz-lean"]
def MetzLean : Prop :=
  (∀ (X : Type) [TopologicalSpace X] [T3Space X] [SecondCountableTopology X],
      TopologicalSpace.MetrizableSpace X) ∧
    (∀ (X : Type) [MetricSpace X], ParacompactSpace X) ∧
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ParacompactSpace X], NormalSpace X

/-- Replace `sorry` by your proof. -/
theorem metzLean : MetzLean := by
  sorry

end Math3.Exercises.G1
