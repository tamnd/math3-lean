/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Math3.Core

/-!
# P1 Probability, Chapter 13: exercises

The Lean form of the exercises of Chapter 13 of P1 Probability. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.P1.Ch13Simulation`.
-/

open MeasureTheory Set

namespace Math3.Exercises.P1

/-- **Exercise (the inverse transform in Lean).** In Mathlib, `volume` on `ℝ` is the Lebesgue
measure, and the uniform number `U` is a point of `Set.Ioc 0 1` under `volume`. Prove the step of
`thm:inverse-transform` that needs measure: if `G` satisfies the switching rule
`G(u) ≤ x ↔ u ≤ F(x)` on `(0, 1]` and `F ≤ 1`, then the set where `G(U) ≤ x` has the measure
`F(x)`. -/
@[book "exr:sim-lean"]
def SimLean : Prop :=
  ∀ (F G : ℝ → ℝ), (∀ x, F x ≤ 1) → (∀ u ∈ Ioc (0 : ℝ) 1, ∀ x, G u ≤ x ↔ u ≤ F x) → ∀ x : ℝ,
    volume {u : ℝ | u ∈ Ioc 0 1 ∧ G u ≤ x} = ENNReal.ofReal (F x)

/-- Replace `sorry` by your proof. -/
theorem simLean : SimLean := by
  sorry

end Math3.Exercises.P1
