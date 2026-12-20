/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.CompactOpen
import Math3.Core

/-!
# G1 Topology, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of G1 Topology. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.G1.Ch12FunctionSpaces`.
-/

namespace Math3.Exercises.G1

/-- **Exercise (function spaces in Lean).** In Mathlib, `C(X, Y)` is the space of the continuous
maps from `X` to `Y` with the compact-open topology, and `ContinuousMap.curry` sends a map
`C(X × Y, Z)` to a map `C(X, C(Y, Z))`. Prove in Lean that evaluation `C(X, Y) × X → Y` is
continuous for a locally compact space `X`, that a continuous map `f : X × Y → Z` gives a
continuous map `g : X → C(Y, Z)`, and that for a locally compact space `Y` a continuous map
`g : X → C(Y, Z)` gives a continuous map `X × Y → Z`. -/
@[book "exr:fsp-lean"]
def FspLean : Prop :=
  (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace X],
      Continuous fun p : C(X, Y) × X => p.1 p.2) ∧
    (∀ (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (f : X × Y → Z), Continuous f →
        ∃ g : X → C(Y, Z), Continuous g ∧ ∀ x y, g x y = f (x, y)) ∧
    ∀ (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      [LocallyCompactSpace Y] (g : X → C(Y, Z)), Continuous g →
        Continuous fun p : X × Y => g p.1 p.2

/-- Replace `sorry` by your proof. -/
theorem fspLean : FspLean := by
  sorry

end Math3.Exercises.G1
