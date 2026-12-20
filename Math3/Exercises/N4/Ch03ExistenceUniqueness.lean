/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Math3.Core

/-!
# N4 Ordinary Differential Equations, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of N4 Ordinary Differential Equations. The exercise
is a `def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry`
for you to fill in. The solution is in `Math3.Solutions.N4.Ch03ExistenceUniqueness`.
-/

namespace Math3.Exercises.N4

open Set

/-- **Exercise (uniqueness in Lean).** The theorem `ODE_solution_unique` says that two solutions of
`x' = v(t, x)` on `[a, b]` with the same value at `a` agree on `[a, b]`, when each `v(t, ·)` is
Lipschitz. Use it to prove in Lean that two functions `f, g : ℝ → ℝ` with `f' = f`, `g' = g` and
`f(0) = g(0)` agree on `[0, b]` for each `b`. Then prove that a function with `f' = f` and
`f(0) = 1` is `exp` on `[0, b]`. -/
@[book "exr:exu-lean"]
def ExuLean : Prop :=
  (∀ (f g : ℝ → ℝ) (b : ℝ), (∀ t, HasDerivAt f (f t) t) → (∀ t, HasDerivAt g (g t) t) →
      f 0 = g 0 → EqOn f g (Icc 0 b)) ∧
    ∀ (f : ℝ → ℝ) (b : ℝ), (∀ t, HasDerivAt f (f t) t) → f 0 = 1 → EqOn f Real.exp (Icc 0 b)

/-- Replace `sorry` by your proof. -/
theorem exuLean : ExuLean := by
  sorry

end Math3.Exercises.N4
