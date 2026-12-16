/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.Moments.Covariance
import Math3.Core

/-!
# P1 Probability, Chapter 7: exercises

The Lean form of the exercises of Chapter 7 of P1 Probability. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.P1.Ch07JointDistributions`.
-/

open MeasureTheory ProbabilityTheory

universe u

namespace Math3.Exercises.P1

/-- **Exercise (covariance of independent variables in Lean).** In Mathlib, `cov[X, Y; μ]` is the
covariance, and `ProbabilityTheory.IndepFun.covariance_eq_zero` is part 4 of the rules for the
covariance. Complete the proof: if `X` and `Y` are independent and both have a finite second
moment, then their covariance is zero. Then explain the hypotheses `MemLp X 2 μ` and
`MemLp Y 2 μ` in the words of the chapter. -/
@[book "exr:jd-lean-covariance"]
def JdLeanCovariance : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ),
    IndepFun X Y μ → MemLp X 2 μ → MemLp Y 2 μ → cov[X, Y; μ] = 0

/-- Replace `sorry` by your proof. -/
theorem jdLeanCovariance : JdLeanCovariance.{u} := by
  sorry

end Math3.Exercises.P1
