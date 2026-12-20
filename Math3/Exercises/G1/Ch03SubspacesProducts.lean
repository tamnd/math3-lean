/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Constructions
import Math3.Core

/-!
# G1 Topology, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of G1 Topology. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.G1.Ch03SubspacesProducts`.
-/

namespace Math3.Exercises.G1

/-- **Exercise (products and quotients in Lean).** In Mathlib, the product of a family of spaces
`X : ι → Type` is the type `∀ i, X i` with the product topology, and the quotient of a type by a
relation `r` is `Quot r` with the quotient topology. Prove in Lean that a map `f : Z → ∀ i, X i` is
continuous exactly when each map `fun z => f z i` is continuous, and that `Quot.mk r` is
continuous. -/
@[book "exr:spq-lean"]
def SpqLean : Prop :=
  (∀ (ι Z : Type) (X : ι → Type) [∀ i, TopologicalSpace (X i)] [TopologicalSpace Z]
      (f : Z → ∀ i, X i), Continuous f ↔ ∀ i, Continuous fun z => f z i) ∧
    ∀ (X : Type) [TopologicalSpace X] (r : X → X → Prop), Continuous (Quot.mk r)

/-- Replace `sorry` by your proof. -/
theorem spqLean : SpqLean := by
  sorry

end Math3.Exercises.G1
