/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.GDelta.Basic
import Math3.Core

/-!
# N3 Real Analysis, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of N3 Real Analysis. The exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solution is in `Math3.Solutions.N3.Ch09Baire`.
-/

namespace Math3.Exercises.N3

/-- **Exercise (the Baire theorem in Lean).** Mathlib writes `Dense s`, `IsOpen s` and `IsGδ s`, and
`BaireSpace X` for a Baire space. Prove in Lean that the intersection of a sequence of dense open
sets of a complete metric space is dense; that the set of the irrational numbers is a `G_δ` set of
`ℝ`; that the set of the points where a function `f : ℝ → ℝ` is continuous is a `G_δ` set; and the
uniform boundedness principle. -/
@[book "exr:baire-lean"]
def BaireLean : Prop :=
  (∀ (X : Type) [MetricSpace X] [CompleteSpace X] (U : ℕ → Set X), (∀ n, IsOpen (U n)) →
      (∀ n, Dense (U n)) → Dense (⋂ n, U n)) ∧
    IsGδ {x : ℝ | Irrational x} ∧
    (∀ f : ℝ → ℝ, IsGδ {x | ContinuousAt f x}) ∧
    ∀ (E F ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ι → E →L[ℝ] F),
      (∀ x, ∃ C, ∀ i, ‖T i x‖ ≤ C) → ∃ C', ∀ i, ‖T i‖ ≤ C'

/-- Replace `sorry` by your proof. -/
theorem baireLean : BaireLean := by
  sorry

end Math3.Exercises.N3
