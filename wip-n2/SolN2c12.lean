/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Math3.Exercises.N2.Ch12LineIntegrals

/-!
# N2 Multivariable Calculus, Chapter 12: solutions

The solutions of the Lean exercises of Chapter 12 of N2 Multivariable Calculus, stated in
`Math3.Exercises.N2.Ch12LineIntegrals`. Each proof here is complete.
-/

namespace Math3.Solutions.N2

open intervalIntegral Math3.Exercises.N2

/-- Solution of the exercise `exr:li-gradient-lean`: the chain rule `HasFDerivAt.comp_hasDerivAt`
gives the derivative of `t ↦ f(γ(t))`, and `integral_eq_sub_of_hasDerivAt` is the second
fundamental theorem. The integrand is integrable because it is continuous. -/
@[book "exr:li-gradient-lean"]
theorem liGradientLean : LiGradientLean := by
  intro f γ hf hγ a b
  apply integral_eq_sub_of_hasDerivAt
  · intro t _
    have h1 : HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) :=
      (hf.differentiable one_ne_zero (γ t)).hasFDerivAt
    have h2 : HasDerivAt γ (deriv γ t) t := (hγ.differentiable one_ne_zero t).hasDerivAt
    exact h1.comp_hasDerivAt t h2
  · apply Continuous.intervalIntegrable
    have h1 : Continuous fun t => fderiv ℝ f (γ t) :=
      (hf.continuous_fderiv one_ne_zero).comp hγ.continuous
    have h2 : Continuous fun t => deriv γ t := hγ.continuous_deriv_one
    exact h1.clm_apply h2

end Math3.Solutions.N2
