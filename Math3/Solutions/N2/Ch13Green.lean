/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Math3.Exercises.N2.Ch13Green

/-!
# N2 Multivariable Calculus, Chapter 13: solutions

The solutions of the Lean exercises of Chapter 13 of N2 Multivariable Calculus, stated in
`Math3.Exercises.N2.Ch13Green`. Each proof here is complete.
-/

namespace Math3.Solutions.N2

open MeasureTheory Set Math3.Exercises.N2

/-- Solution of the exercise `exr:green-rectangle-lean`: apply
`integral2_divergence_prod_of_hasFDerivAt` to `f = Q` and `g = -P` with the derivatives
`fderiv ℝ Q` and `-fderiv ℝ P`. The functions are continuous because they are differentiable, and
the integrand is continuous on the compact rectangle, so it is integrable there. -/
@[book "exr:green-rectangle-lean"]
theorem greenRectangleLean : GreenRectangleLean := by
  intro P Q hP hQ hP' hQ' a b c d
  have hc : Continuous fun p => fderiv ℝ Q p (1, 0) + (-fderiv ℝ P p) (0, 1) :=
    (hQ'.clm_apply continuous_const).add (hP'.neg.clm_apply continuous_const)
  have h := integral2_divergence_prod_of_hasFDerivAt Q (fun p => -P p) (fderiv ℝ Q)
    (fun p => -fderiv ℝ P p) a c b d hQ.continuous.continuousOn hP.continuous.neg.continuousOn
    (fun p _ => (hQ p).hasFDerivAt) (fun p _ => (hP p).hasFDerivAt.neg)
    (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  simp only [neg_apply, ← sub_eq_add_neg, intervalIntegral.integral_neg] at h
  rw [h]
  ring

end Math3.Solutions.N2
