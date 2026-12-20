/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Math3.Exercises.N4.Ch03ExistenceUniqueness

/-!
# N4 Ordinary Differential Equations, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of N4 Ordinary Differential Equations, stated in
`Math3.Exercises.N4.Ch03ExistenceUniqueness`. The proof here is complete.
-/

namespace Math3.Solutions.N4

open Set Math3.Exercises.N4

/-- Solution of the exercise `exr:exu-lean`. The field is `v(t, y) = y`, which is the identity in
`y` and so Lipschitz with the constant `1` (`LipschitzWith.id`). A derivative at a point gives the
continuity and the derivative within `[t, ∞)` that `ODE_solution_unique` asks for. The second part
is the first one with `g = exp`. -/
@[book "exr:exu-lean"]
theorem exuLean : ExuLean := by
  have key : ∀ (f g : ℝ → ℝ) (b : ℝ), (∀ t, HasDerivAt f (f t) t) →
      (∀ t, HasDerivAt g (g t) t) → f 0 = g 0 → EqOn f g (Icc 0 b) := by
    intro f g b hf hg h0
    exact ODE_solution_unique (v := fun _ => id) (K := 1) (fun _ => LipschitzWith.id)
      (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivWithinAt)
      (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => (hg t).hasDerivWithinAt) h0
  exact ⟨key, fun f b hf h1 => key f Real.exp b hf Real.hasDerivAt_exp (by simp [h1])⟩

end Math3.Solutions.N4
