/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Math3.Core

/-!
# N2 Multivariable Calculus, Chapter 15: exercises

The Lean form of the exercises of Chapter 15 of N2 Multivariable Calculus. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.N2.Ch15StokesGauss`.
-/

namespace Math3.Exercises.N2

/-- **Exercise (Gauss's theorem for a box in Lean).** State and prove Gauss's theorem for a box
`[a, b]` in `ℝ^3`, for a field `F = (F 0, F 1, F 2)` of class `C^1` on all of `ℝ^3`. The divergence
is `∑ i, ∂F_i/∂x_i`, and the flux through the two faces orthogonal to the axis `i` is the
difference of two integrals over the box `[a ∘ i.succAbove, b ∘ i.succAbove]` of `ℝ^2`. Use
`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'` with the empty set of bad
points. -/
@[book "exr:sg-gauss-lean"]
def SgGaussLean : Prop :=
  ∀ F : Fin 3 → (Fin 3 → ℝ) → ℝ, (∀ i, ContDiff ℝ 1 (F i)) → ∀ a b : Fin 3 → ℝ, a ≤ b →
    ∫ x in Set.Icc a b, ∑ i, fderiv ℝ (F i) x (Pi.single i 1) =
      ∑ i : Fin 3,
        ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F i (i.insertNth (b i) y)) -
          ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F i (i.insertNth (a i) y))

/-- Replace `sorry` by your proof. -/
theorem sgGaussLean : SgGaussLean := by
  sorry

end Math3.Exercises.N2
