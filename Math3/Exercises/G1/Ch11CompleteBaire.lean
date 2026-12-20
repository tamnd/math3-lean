/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Polish
import Math3.Core

/-!
# G1 Topology, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of G1 Topology. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.G1.Ch11CompleteBaire`.
-/

namespace Math3.Exercises.G1

/-- **Exercise (Baire spaces in Lean).** In Mathlib, `BaireSpace X` says that each countable
intersection of dense open sets of `X` is dense, `IsGδ s` says that `s` is a countable
intersection of open sets, and `PolishSpace X` says that `X` is a separable completely metrizable
space. Prove in Lean that in a Baire space a countable intersection of dense open sets is dense,
with `dense_iInter_of_isOpen`, and that a `G_δ` set of a Polish space is Polish. -/
@[book "exr:cplt-lean"]
def CpltLean : Prop :=
  (∀ (X : Type) [TopologicalSpace X] [BaireSpace X] (f : ℕ → Set X),
      (∀ n, IsOpen (f n)) → (∀ n, Dense (f n)) → Dense (⋂ n, f n)) ∧
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (s : Set X), IsGδ s → PolishSpace s

/-- Replace `sorry` by your proof. -/
theorem cpltLean : CpltLean := by
  sorry

end Math3.Exercises.G1
