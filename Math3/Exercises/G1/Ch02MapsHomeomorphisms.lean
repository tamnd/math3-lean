/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Continuous
import Math3.Core

/-!
# G1 Topology, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of G1 Topology. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.G1.Ch02MapsHomeomorphisms`.
-/

namespace Math3.Exercises.G1

/-- **Exercise (continuous maps in Lean).** In Mathlib, `Continuous f` says that a map
`f : X → Y` between topological spaces is continuous, and `IsClosed s` says that `s` is closed.
Prove in Lean that `f` is continuous exactly when the preimage of each closed set is closed, and
that the composite of two continuous maps is continuous. -/
@[book "exr:tmap-lean"]
def TmapLean : Prop :=
  (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f ↔ ∀ s, IsClosed s → IsClosed (f ⁻¹' s)) ∧
    ∀ (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (f : X → Y)
      (g : Y → Z), Continuous f → Continuous g → Continuous (g ∘ f)

/-- Replace `sorry` by your proof. -/
theorem tmapLean : TmapLean := by
  sorry

end Math3.Exercises.G1
