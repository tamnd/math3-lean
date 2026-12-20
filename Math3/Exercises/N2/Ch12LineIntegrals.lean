/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Math3.Core

/-!
# N2 Multivariable Calculus, Chapter 12: exercises

The Lean form of the exercises of Chapter 12 of N2 Multivariable Calculus. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.N2.Ch12LineIntegrals`.
-/

namespace Math3.Exercises.N2

/-- **Exercise (the gradient theorem in Lean).** Prove the gradient theorem for a curve of class
`C^1` in the plane. The integrand `fderiv ℝ f (γ t) (deriv γ t)` is `∇f(γ(t)) · γ'(t)`. Use the
chain rule `HasFDerivAt.comp_hasDerivAt` and the second fundamental theorem
`intervalIntegral.integral_eq_sub_of_hasDerivAt`. -/
@[book "exr:li-gradient-lean"]
def LiGradientLean : Prop :=
  ∀ (f : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ), ContDiff ℝ 1 f → ContDiff ℝ 1 γ → ∀ a b : ℝ,
    ∫ t in a..b, fderiv ℝ f (γ t) (deriv γ t) = f (γ b) - f (γ a)

/-- Replace `sorry` by your proof. -/
theorem liGradientLean : LiGradientLean := by
  sorry

end Math3.Exercises.N2
