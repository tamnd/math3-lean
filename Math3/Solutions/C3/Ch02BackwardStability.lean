/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Math3.Exercises.C3.Ch02BackwardStability

/-!
# C3 Numerical Linear Algebra, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of C3 Numerical Linear Algebra, stated in
`Math3.Exercises.C3.Ch02BackwardStability`. The proof here is complete.
-/

namespace Math3.Solutions.C3

open Math3.Exercises.C3

/-- Solution of the exercise `exr:bks-lean-gamma-two`.
The bound clears the denominator. For two roundings, `(1 + d₁)(1 + d₂) - 1` is at most
`|d₁| + |d₂| + |d₁| |d₂| ≤ (1 + u)^2 - 1`. -/
@[book "exr:bks-lean-gamma-two"]
theorem bksLeanGammaTwo : BksLeanGammaTwo := by
  delta BksLeanGammaTwo
  have hg : ∀ u : ℝ, 0 ≤ u → 2 * u < 1 → (1 + u) ^ 2 - 1 ≤ 2 * u / (1 - 2 * u) := by
    intro u h0 h1
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg u, mul_nonneg h0 (sq_nonneg u)]
  refine ⟨hg, fun u d₁ d₂ h0 h1 hd₁ hd₂ => ?_⟩
  have hp := mul_le_mul hd₁ hd₂ (abs_nonneg d₂) h0
  calc |(1 + d₁) * (1 + d₂) - 1| = |d₁ + d₂ + d₁ * d₂| := by ring_nf
    _ ≤ |d₁| + |d₂| + |d₁ * d₂| := abs_add_three _ _ _
    _ = |d₁| + |d₂| + |d₁| * |d₂| := by rw [abs_mul]
    _ ≤ (1 + u) ^ 2 - 1 := by nlinarith
    _ ≤ 2 * u / (1 - 2 * u) := hg u h0 h1

end Math3.Solutions.C3
