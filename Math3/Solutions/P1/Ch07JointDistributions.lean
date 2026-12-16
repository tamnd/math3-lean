/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.P1.Ch07JointDistributions

/-!
# P1 Probability, Chapter 7: solutions

The solutions of the Lean exercises of Chapter 7 of P1 Probability. Each proof here is complete.
-/

open MeasureTheory ProbabilityTheory

universe u

namespace Math3.Solutions.P1

/-- Solution of the exercise `exr:jd-lean-covariance`. The theorem
`ProbabilityTheory.IndepFun.covariance_eq_zero` is the statement. The hypothesis `MemLp X 2 μ`
says that `X` is measurable up to a null set and that `E[X²] < ∞`, the finite second moment that
the rules for the covariance ask for. -/
@[book "exr:jd-lean-covariance"]
theorem jdLeanCovariance : Math3.Exercises.P1.JdLeanCovariance.{u} :=
  fun _ _ _ _ _ h hX hY => h.covariance_eq_zero hX hY

end Math3.Solutions.P1
