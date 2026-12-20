/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.ODE.Gronwall
import Math3.Core

/-!
# N4 Ordinary Differential Equations, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of N4 Ordinary Differential Equations. The exercise
is a `def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry`
for you to fill in. The solution is in `Math3.Solutions.N4.Ch04Dependence`.
-/

namespace Math3.Exercises.N4

open Set

/-- **Exercise (the lemma of Gronwall in Lean).** Prove in Lean, from
`norm_le_gronwallBound_of_norm_deriv_right_le`, that a function `f` on `[0, b]` with
`‖f(0)‖ ≤ 1` and `‖f'(x)‖ ≤ 2 ‖f(x)‖` satisfies `‖f(x)‖ ≤ e^{2x}`. The function is continuous on
`[0, b]` and has the right derivative `f'(x)` at each `x ∈ [0, b)`. Then prove from
`discrete_gronwall` that `u_{n+1} ≤ (1 + h) u_n + C` with `u_0 = 0`, `h ≥ 0` and `C ≥ 0` gives
`u_n ≤ n C e^{nh}`. -/
@[book "exr:dep-lean"]
def DepLean : Prop :=
  (∀ (f f' : ℝ → ℝ) (b : ℝ), ContinuousOn f (Icc 0 b) →
      (∀ x ∈ Ico 0 b, HasDerivWithinAt f (f' x) (Ici x) x) → ‖f 0‖ ≤ 1 →
      (∀ x ∈ Ico 0 b, ‖f' x‖ ≤ 2 * ‖f x‖) → ∀ x ∈ Icc 0 b, ‖f x‖ ≤ Real.exp (2 * x)) ∧
    ∀ (u : ℕ → ℝ) (h C : ℝ), 0 ≤ h → 0 ≤ C → u 0 = 0 →
      (∀ n, u (n + 1) ≤ (1 + h) * u n + C) → ∀ n : ℕ, u n ≤ n * C * Real.exp (n * h)

/-- Replace `sorry` by your proof. -/
theorem depLean : DepLean := by
  sorry

end Math3.Exercises.N4
