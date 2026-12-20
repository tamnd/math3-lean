/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Math3.Core

/-!
# N2 Multivariable Calculus, Chapter 9: exercises

The Lean form of the exercises of Chapter 9 of N2 Multivariable Calculus. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.N2.Ch09Lagrange`.
-/

namespace Math3.Exercises.N2

/-- **Exercise (the rule of Lagrange in Lean).** Mathlib states the rule of Lagrange in a weak
form: by `IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d`, there are numbers `μ` and
`ν`, not both 0, with `μ • g' + ν • f' = 0`. Prove the form of the book: if moreover `g' ≠ 0`,
then `f' = c • g'` for some real number `c`. -/
@[book "exr:lag-lean"]
def LagLean : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {a : E}
    {f' g' : StrongDual ℝ E}, IsLocalExtrOn f {x | g x = g a} a → HasStrictFDerivAt g g' a →
      HasStrictFDerivAt f f' a → g' ≠ 0 → ∃ c : ℝ, f' = c • g'

/-- Replace `sorry` by your proof. -/
theorem lagLean : LagLean := by
  sorry

end Math3.Exercises.N2
