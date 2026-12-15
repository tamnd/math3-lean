/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.ConditionalProbability
import Math3.Core

/-!
# P1 Probability, Chapter 2: exercises

The Lean form of the exercises of Chapter 2 of P1 Probability. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.P1.Ch02ConditionalProbability`.
-/

universe u

open MeasureTheory ProbabilityTheory

namespace Math3.Exercises.P1

/-- **Exercise (Bayes's rule in Lean).** In Mathlib, `ProbabilityTheory.cond μ s` is the measure
`μ` conditioned on the set `s`, and the notation `μ[t | s]` is the conditional probability of `t`
given `s`. Prove Bayes's rule in the form `μ[A | B] = (μ B)⁻¹ * μ[B | A] * μ A`. The theorem
`ProbabilityTheory.cond_eq_inv_mul_cond_mul` does the main work; read its statement first and
decide which set is which. -/
@[book "exr:cp-bayes-lean"]
def CpBayesLean : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (A B : Set Ω),
    MeasurableSet A → MeasurableSet B → μ[A | B] = (μ B)⁻¹ * μ[B | A] * μ A

/-- Replace `sorry` by your proof. -/
theorem cpBayesLean : CpBayesLean.{u} := by
  sorry

end Math3.Exercises.P1
