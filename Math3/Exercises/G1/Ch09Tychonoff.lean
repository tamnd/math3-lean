/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Compactness.Compact
import Math3.Core

/-!
# G1 Topology, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of G1 Topology. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.G1.Ch09Tychonoff`.
-/

namespace Math3.Exercises.G1

/-- **Exercise (the theorem of Tychonoff in Lean).** In Mathlib, `Set.pi Set.univ s` is the
product of the sets `s i`, and `CompactSpace X` says that the space `X` is compact. Prove in Lean
that a product of compact sets is compact, with `isCompact_univ_pi`, and that a product of compact
spaces is compact. -/
@[book "exr:tych-lean"]
def TychLean : Prop :=
  (∀ (ι : Type) (X : ι → Type) [∀ i, TopologicalSpace (X i)] (s : ∀ i, Set (X i)),
      (∀ i, IsCompact (s i)) → IsCompact (Set.pi Set.univ s)) ∧
    ∀ (ι : Type) (X : ι → Type) [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)],
      CompactSpace (∀ i, X i)

/-- Replace `sorry` by your proof. -/
theorem tychLean : TychLean := by
  sorry

end Math3.Exercises.G1
