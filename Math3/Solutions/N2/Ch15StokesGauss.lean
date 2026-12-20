/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Math3.Exercises.N2.Ch15StokesGauss

/-!
# N2 Multivariable Calculus, Chapter 15: solutions

The solutions of the Lean exercises of Chapter 15 of N2 Multivariable Calculus, stated in
`Math3.Exercises.N2.Ch15StokesGauss`. Each proof here is complete.
-/

namespace Math3.Solutions.N2

open MeasureTheory Set Math3.Exercises.N2

/-- Solution of the exercise `exr:sg-gauss-lean`: apply
`integral_divergence_of_hasFDerivAt_off_countable'` to the family `F` with the derivatives
`fderiv ℝ (F i)` and the empty set of bad points. Each `F i` is continuous and differentiable,
and the divergence is continuous, so it is integrable on the compact box. -/
@[book "exr:sg-gauss-lean"]
theorem sgGaussLean : SgGaussLean := by
  intro F hF a b hab
  have hc : Continuous fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1) :=
    continuous_finsetSum _ fun i _ =>
      ((hF i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact integral_divergence_of_hasFDerivAt_off_countable' a b hab F
    (fun i x => fderiv ℝ (F i) x) ∅ countable_empty (fun i => (hF i).continuous.continuousOn)
    (fun x _ i => ((hF i).differentiable one_ne_zero x).hasFDerivAt)
    (hc.continuousOn.integrableOn_compact isCompact_Icc)

end Math3.Solutions.N2
