/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Math3.Core

/-!
# P1 Probability, Chapter 1: exercises

The Lean form of the exercises of Chapter 1 of P1 Probability. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.P1.Ch01ProbabilitySpaces`.
-/

namespace Math3.Exercises.P1

open MeasureTheory

universe u

/-- **Exercise (the union bound in Lean).** In Mathlib a probability space is a type `Ω` with a
`MeasurableSpace` and a measure `P` with `IsProbabilityMeasure P`. The union bound for a sequence
of sets is the theorem `MeasureTheory.measure_iUnion_le`. Complete the proof. Here `⋃ n, A n` is
the union of the sequence, and `∑' n` is the sum of a series. Compare the statement with the union
bound of the book. Which hypothesis of the theorem does the Lean statement not need?

In Lean: the book states the exercise as an `example` with `Ω : Type*`; here it is a `Prop` that
quantifies over `Ω : Type u`. -/
@[book "exr:ps-lean-union-bound"]
def PsLeanUnionBound : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω),
    P (⋃ n, A n) ≤ ∑' n, P (A n)

/-- Replace `sorry` by your proof. -/
theorem psLeanUnionBound : PsLeanUnionBound.{u} := by
  sorry

end Math3.Exercises.P1
