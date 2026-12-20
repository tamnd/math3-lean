/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Math3.Core

/-!
# N2 Multivariable Calculus, Chapter 13: exercises

The Lean form of the exercises of Chapter 13 of N2 Multivariable Calculus. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.N2.Ch13Green`.
-/

namespace Math3.Exercises.N2

/-- **Exercise (Green's theorem for a rectangle in Lean).** Prove Green's theorem for the rectangle
`[a, b] × [c, d]` and real functions `P` and `Q` that are differentiable at each point of the plane
and have continuous derivatives. The partial derivatives `∂Q/∂x` and `∂P/∂y` are
`fderiv ℝ Q p (1, 0)` and `fderiv ℝ P p (0, 1)`, and the right side is the line integral over the
four sides. Apply `MeasureTheory.integral2_divergence_prod_of_hasFDerivAt` to `f = Q` and
`g = -P`. -/
@[book "exr:green-rectangle-lean"]
def GreenRectangleLean : Prop :=
  ∀ (P Q : ℝ × ℝ → ℝ), Differentiable ℝ P → Differentiable ℝ Q →
    Continuous (fderiv ℝ P) → Continuous (fderiv ℝ Q) → ∀ a b c d : ℝ,
    ∫ x in a..b, ∫ y in c..d, (fderiv ℝ Q (x, y) (1, 0) - fderiv ℝ P (x, y) (0, 1)) =
      (∫ x in a..b, P (x, c)) + (∫ y in c..d, Q (b, y)) - (∫ x in a..b, P (x, d)) -
        ∫ y in c..d, Q (a, y)

/-- Replace `sorry` by your proof. -/
theorem greenRectangleLean : GreenRectangleLean := by
  sorry

end Math3.Exercises.N2
