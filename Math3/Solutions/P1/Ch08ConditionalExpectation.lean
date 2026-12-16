/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.P1.Ch08ConditionalExpectation

/-!
# P1 Probability, Chapter 8: solutions

The solutions of the Lean exercises of Chapter 8 of P1 Probability. Each proof here is complete.
-/

open MeasureTheory ProbabilityTheory

universe u

namespace Math3.Solutions.P1

/-- Solution of the exercise `exr:ce-lean-tower`. The theorem `MeasureTheory.integral_condExp`
is the statement: the measure `P` is finite, so its trim to `m` is σ-finite. -/
@[book "exr:ce-lean-tower"]
theorem ceLeanTower : Math3.Exercises.P1.CeLeanTower.{u} :=
  fun _ _ _ _ _ hm _ => integral_condExp hm

end Math3.Solutions.P1
