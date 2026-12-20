/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Math3.Core

/-!
# N4 Ordinary Differential Equations, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of N4 Ordinary Differential Equations. The exercise
is a `def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry`
for you to fill in. The solution is in `Math3.Solutions.N4.Ch06SeriesSolutions`.
-/

namespace Math3.Exercises.N4

/-- **Exercise (series solutions in Lean).** Prove in Lean that `P₂(t) = (3t² - 1)/2` solves
Legendre's equation `(1 - t²) y'' - 2t y' + 6 y = 0` for all real `t`, with the derivatives
written as `deriv`. -/
@[book "exr:frob-lean"]
def FrobLean : Prop :=
  ∀ t : ℝ,
    (1 - t ^ 2) * deriv (deriv fun s : ℝ => (3 * s ^ 2 - 1) / 2) t
      - 2 * t * deriv (fun s : ℝ => (3 * s ^ 2 - 1) / 2) t
      + 6 * ((3 * t ^ 2 - 1) / 2) = 0

/-- Replace `sorry` by your proof. -/
theorem frobLean : FrobLean := by
  sorry

end Math3.Exercises.N4
