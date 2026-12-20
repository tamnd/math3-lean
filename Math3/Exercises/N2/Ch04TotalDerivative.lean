/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Math3.Core

/-!
# N2 Multivariable Calculus, Chapter 4: exercises

The Lean form of the exercises of Chapter 4 of N2 Multivariable Calculus. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.N2.Ch04TotalDerivative`.
-/

namespace Math3.Exercises.N2

/-- **Exercise (the derivative of a product in Lean).** Take the plane as `ℝ × ℝ`, with the
projections `ContinuousLinearMap.fst ℝ ℝ ℝ` and `ContinuousLinearMap.snd ℝ ℝ ℝ`. Prove that
`f(x, y) = x y` has at `p = (p_1, p_2)` the derivative `p_1 snd + p_2 fst`, in the sense of
`HasFDerivAt`. Then prove that this map sends `(h, k)` to `p_1 k + p_2 h`. -/
@[book "exr:tot-product-lean"]
def TotProductLean : Prop :=
  ∀ p : ℝ × ℝ,
    HasFDerivAt (fun q : ℝ × ℝ => q.1 * q.2)
      (p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) p ∧
    ∀ h k : ℝ,
      (p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) (h, k) =
        p.1 * k + p.2 * h

/-- Replace `sorry` by your proof. -/
theorem totProductLean : TotProductLean := by
  sorry

end Math3.Exercises.N2
