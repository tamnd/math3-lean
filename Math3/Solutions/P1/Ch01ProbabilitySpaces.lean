/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.P1.Ch01ProbabilitySpaces

/-!
# P1 Probability, Chapter 1: solutions

The solutions of the Lean exercises of Chapter 1 of P1 Probability. Each proof here is complete.
-/

namespace Math3.Solutions.P1

open MeasureTheory

universe u

/-- Solution of the exercise `exr:ps-lean-union-bound`. The theorem `measure_iUnion_le` of
Mathlib applies directly. The Lean statement does not ask that the sets `A n` be measurable, that
is, events: a measure in Mathlib gives a value to every subset, through its outer measure, and the
union bound holds for all subsets. The values lie in `[0, ∞]`, so the sum always exists. The
instance `IsProbabilityMeasure P` is not needed either. -/
@[book "exr:ps-lean-union-bound"]
theorem psLeanUnionBound : Math3.Exercises.P1.PsLeanUnionBound.{u} := by
  intro Ω _ P _ A
  exact measure_iUnion_le A

end Math3.Solutions.P1
