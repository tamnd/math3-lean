/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Math3.Core

/-!
# P1 Probability, Chapter 8: exercises

The Lean form of the exercises of Chapter 8 of P1 Probability. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.P1.Ch08ConditionalExpectation`.
-/

open MeasureTheory ProbabilityTheory

universe u

namespace Math3.Exercises.P1

/-- **Exercise (the tower rule in Lean).** In Mathlib, the conditional expectation of `Y` with
respect to a σ-algebra `m` is `P[Y | m]`, from `MeasureTheory.condExp`, as in `def:ce-general`
with the σ-algebra `m` in place of `σ(X)`. The condition `hm : m ≤ m₀` says that `m` is a part of
the σ-algebra of events. The tower rule is the theorem `MeasureTheory.integral_condExp`. Complete
the proof: `∫ P[Y | m] dP = ∫ Y dP`. -/
@[book "exr:ce-lean-tower"]
def CeLeanTower : Prop :=
  ∀ (Ω : Type u) [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : MeasurableSpace Ω), m ≤ m₀ → ∀ Y : Ω → ℝ,
      ∫ ω, (P[Y | m]) ω ∂P = ∫ ω, Y ω ∂P

/-- Replace `sorry` by your proof. -/
theorem ceLeanTower : CeLeanTower.{u} := by
  sorry

end Math3.Exercises.P1
