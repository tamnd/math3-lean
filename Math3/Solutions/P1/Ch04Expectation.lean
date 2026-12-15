/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.P1.Ch04Expectation

/-!
# P1 Probability, Chapter 4: solutions

The solutions of the Lean exercises of Chapter 4 of P1 Probability. Each proof here is complete.
-/

open MeasureTheory ProbabilityTheory

universe u

namespace Math3.Solutions.P1

/-- Solution of the exercise `exr:exp-lean-chebyshev`. The theorem
`ProbabilityTheory.meas_ge_le_variance_div_sq` is the statement, for the measure `P`. -/
@[book "exr:exp-lean-chebyshev"]
theorem expLeanChebyshev : Math3.Exercises.P1.ExpLeanChebyshev.{u} :=
  fun _ _ _ _ _ hX _ ht => meas_ge_le_variance_div_sq hX ht

end Math3.Solutions.P1
