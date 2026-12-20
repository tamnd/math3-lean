/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Separation.Regular
import Math3.Core

/-!
# G1 Topology, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of G1 Topology. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.G1.Ch07UrysohnTietze`.
-/

namespace Math3.Exercises.G1

/-- **Exercise (Urysohn's lemma in Lean).** In Mathlib, `NormalSpace X` says that two disjoint
closed sets of `X` have disjoint neighbourhoods, and `exists_continuous_zero_one_of_isClosed` is
the lemma of Urysohn: it gives a function `f : C(X, ℝ)` that is `0` on the first set, `1` on the
second, and takes values in `[0, 1]`. Prove in Lean that two disjoint closed sets of a normal space
lie in disjoint open sets. -/
@[book "exr:ury-lean"]
def UryLean : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [NormalSpace X] (s t : Set X), IsClosed s → IsClosed t →
    Disjoint s t → ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ s ⊆ u ∧ t ⊆ v ∧ Disjoint u v

/-- Replace `sorry` by your proof. -/
theorem uryLean : UryLean := by
  sorry

end Math3.Exercises.G1
