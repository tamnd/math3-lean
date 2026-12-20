/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Connected.Basic
import Math3.Core

/-!
# G1 Topology, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of G1 Topology. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.G1.Ch04Connected`.
-/

namespace Math3.Exercises.G1

/-- **Exercise (connected sets in Lean).** In Mathlib, a set `s` is connected when
`IsConnected s` holds. Prove in Lean that the image of a connected set under a continuous map is
connected, and that the product set `Set.univ.pi s` is connected when each `s i` is connected. -/
@[book "exr:tcon-lean"]
def TconLean : Prop :=
  (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (s : Set X) (f : X → Y),
      IsConnected s → Continuous f → IsConnected (f '' s)) ∧
    ∀ (ι : Type) (X : ι → Type) [∀ i, TopologicalSpace (X i)] (s : ∀ i, Set (X i)),
      (∀ i, IsConnected (s i)) → IsConnected (Set.univ.pi s)

/-- Replace `sorry` by your proof. -/
theorem tconLean : TconLean := by
  sorry

end Math3.Exercises.G1
