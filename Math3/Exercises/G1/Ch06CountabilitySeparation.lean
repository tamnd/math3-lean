/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Separation.Regular
import Math3.Core

/-!
# G1 Topology, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of G1 Topology. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.G1.Ch06CountabilitySeparation`.
-/

namespace Math3.Exercises.G1

/-- **Exercise (separation axioms in Lean).** In Mathlib, `T1Space X` says that `X` is a `T₁`
space, `NormalSpace X` says that disjoint closed sets of `X` have disjoint neighbourhoods, and
`Topology.IsClosedEmbedding f` says that `f` is a closed embedding. Prove in Lean that each finite
set of a `T₁` space is closed, and that a space with a closed embedding into a normal space is
normal. Mathlib's `NormalSpace` does not contain the condition `T₁`. -/
@[book "exr:sax-lean"]
def SaxLean : Prop :=
  (∀ (X : Type) [TopologicalSpace X] [T1Space X] (s : Set X), s.Finite → IsClosed s) ∧
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [NormalSpace Y] (f : X → Y),
      Topology.IsClosedEmbedding f → NormalSpace X

/-- Replace `sorry` by your proof. -/
theorem saxLean : SaxLean := by
  sorry

end Math3.Exercises.G1
