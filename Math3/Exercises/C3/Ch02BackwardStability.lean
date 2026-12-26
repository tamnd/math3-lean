/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of C3 Numerical Linear Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.C3.Ch02BackwardStability`.
-/

namespace Math3.Exercises.C3

/-- **Exercise (γ₂ in Lean).** Check the case $n = 2$ of the rules for $\gamma_n$ in Lean over
$\mathbb{R}$. The first statement is the bound for the largest product $(1 + u)^2$. The second
applies it to two roundings with $\lvert \delta_1 \rvert, \lvert \delta_2 \rvert \le u$. -/
@[book "exr:bks-lean-gamma-two"]
def BksLeanGammaTwo : Prop :=
  (∀ u : ℝ, 0 ≤ u → 2 * u < 1 → (1 + u) ^ 2 - 1 ≤ 2 * u / (1 - 2 * u)) ∧
    ∀ u d₁ d₂ : ℝ, 0 ≤ u → 2 * u < 1 → |d₁| ≤ u → |d₂| ≤ u →
      |(1 + d₁) * (1 + d₂) - 1| ≤ 2 * u / (1 - 2 * u)

/-- Replace `sorry` by your proof. -/
theorem bksLeanGammaTwo : BksLeanGammaTwo := by
  sorry

end Math3.Exercises.C3
