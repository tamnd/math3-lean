/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Math3.Exercises.N4.Ch10Lyapunov

/-!
# N4 Ordinary Differential Equations, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of N4 Ordinary Differential Equations, stated in
`Math3.Exercises.N4.Ch10Lyapunov`. The proof here is complete.
-/

namespace Math3.Solutions.N4

open Math3.Exercises.N4

/-- Solution of the exercise `exr:lyap-lean`. By the chain rule, `V' = 2 x x' + 2 y y' = -2 x² - 2
y²`. `HasDerivAt.pow` and `HasDerivAt.add` give the derivative, and `ring` matches the form. The
derivative is not positive, so `V` is antitone by `antitone_of_hasDerivAt_nonpos`, and `nlinarith`
checks the sign. -/
@[book "exr:lyap-lean"]
theorem lyapLean : LyapLean := by
  intro x y hx hy
  have hd : ∀ t, HasDerivAt (fun t => x t ^ 2 + y t ^ 2) (-2 * (x t ^ 2 + y t ^ 2)) t := by
    intro t
    convert ((hx t).pow 2).add ((hy t).pow 2) using 1
    push_cast
    ring
  refine ⟨hd, antitone_of_hasDerivAt_nonpos hd fun t => ?_⟩
  change -2 * (x t ^ 2 + y t ^ 2) ≤ 0
  nlinarith [sq_nonneg (x t), sq_nonneg (y t)]

end Math3.Solutions.N4
