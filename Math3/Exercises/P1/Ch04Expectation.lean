/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.Moments.Variance
import Math3.Core

/-!
# P1 Probability, Chapter 4: exercises

The Lean form of the exercises of Chapter 4 of P1 Probability. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.P1.Ch04Expectation`.
-/

open MeasureTheory ProbabilityTheory

universe u

namespace Math3.Exercises.P1

/-- **Exercise (Chebyshev in Lean).** In Mathlib, the expectation of `X` under the measure `P` is
the integral `P[X]`, and `variance X P` is the variance. The condition `MemLp X 2 P` says that
`E[X²] < ∞`. Chebyshev's inequality is the theorem `ProbabilityTheory.meas_ge_le_variance_div_sq`.
Complete the proof: for each `t > 0`, `P(|X - E[X]| ≥ t) ≤ Var(X) / t²`. -/
@[book "exr:exp-lean-chebyshev"]
def ExpLeanChebyshev : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ),
    MemLp X 2 P → ∀ t : ℝ, 0 < t →
      P {ω | t ≤ |X ω - P[X]|} ≤ ENNReal.ofReal (variance X P / t ^ 2)

/-- Replace `sorry` by your proof. -/
theorem expLeanChebyshev : ExpLeanChebyshev.{u} := by
  sorry

end Math3.Exercises.P1
