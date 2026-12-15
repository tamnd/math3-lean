/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.P1.Ch02ConditionalProbability

/-!
# P1 Probability, Chapter 2: solutions

The solutions of the Lean exercises of Chapter 2 of P1 Probability. Each proof here is complete.
-/

universe u

open MeasureTheory ProbabilityTheory

namespace Math3.Solutions.P1

/-- Solution of the exercise `exr:cp-bayes-lean`. The theorem `cond_eq_inv_mul_cond_mul hms hmt μ`
proves `μ[t | s] = (μ s)⁻¹ * μ[s | t] * μ t`. Here `t` is `A` and `s` is `B`, so the proof that
`B` is measurable comes first. -/
@[book "exr:cp-bayes-lean"]
theorem cpBayesLean : Math3.Exercises.P1.CpBayesLean.{u} := by
  intro Ω _ μ _ A B hA hB
  exact cond_eq_inv_mul_cond_mul hB hA μ

end Math3.Solutions.P1
