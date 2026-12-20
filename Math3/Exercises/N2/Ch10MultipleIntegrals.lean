/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Math3.Core

/-!
# N2 Multivariable Calculus, Chapter 10: exercises

The Lean form of the exercises of Chapter 10 of N2 Multivariable Calculus. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.N2.Ch10MultipleIntegrals`.
-/

namespace Math3.Exercises.N2

open MeasureTheory

/-- **Exercise (Fubini's theorem in Lean).** Let `f : ℝ × ℝ → ℝ` be continuous. Prove that the
integral of `f` over the rectangle `[a, b] × [c, d]` equals the iterated integral, with
`MeasureTheory.setIntegral_prod`, and that the two iterated integrals are equal, with
`MeasureTheory.integral_integral_swap`. -/
@[book "exr:mult-fubini-lean"]
def MultFubiniLean : Prop :=
  ∀ (f : ℝ × ℝ → ℝ), Continuous f → ∀ a b c d : ℝ,
    (∫ p in Set.Icc a b ×ˢ Set.Icc c d, f p
      = ∫ x in Set.Icc a b, ∫ y in Set.Icc c d, f (x, y)) ∧
    ∫ x in Set.Icc a b, ∫ y in Set.Icc c d, f (x, y)
      = ∫ y in Set.Icc c d, ∫ x in Set.Icc a b, f (x, y)

/-- Replace `sorry` by your proof. -/
theorem multFubiniLean : MultFubiniLean := by
  sorry

end Math3.Exercises.N2
