/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Math3.Core

/-!
# N4 Ordinary Differential Equations, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of N4 Ordinary Differential Equations. The exercise
is a `def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry`
for you to fill in. The solution is in `Math3.Solutions.N4.Ch10Lyapunov`.
-/

namespace Math3.Exercises.N4

/-- **Exercise (Lyapunov functions in Lean).** Let `x, y : ℝ → ℝ` solve `x' = -x`, `y' = -y`, given
as `HasDerivAt x (-x t) t` and `HasDerivAt y (-y t) t` for all `t`. Prove in Lean that `V(t) = x(t)²
+ y(t)²` has the derivative `-2 V(t)`, and that `V` is antitone. -/
@[book "exr:lyap-lean"]
def LyapLean : Prop :=
  ∀ x y : ℝ → ℝ, (∀ t, HasDerivAt x (-x t) t) → (∀ t, HasDerivAt y (-y t) t) →
    (∀ t, HasDerivAt (fun t => x t ^ 2 + y t ^ 2) (-2 * (x t ^ 2 + y t ^ 2)) t) ∧
      Antitone (fun t => x t ^ 2 + y t ^ 2)

/-- Replace `sorry` by your proof. -/
theorem lyapLean : LyapLean := by
  sorry

end Math3.Exercises.N4
