/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Math3.Core

/-!
# N13 Harmonic Analysis, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of N13 Harmonic Analysis. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.N13.Ch02Interpolation`.
-/

namespace Math3.Exercises.N13

/-- **Exercise (the weighted inequality of the means in Lean).** State and prove in Lean that
$a^{1-\theta} b^\theta \le (1 - \theta) a + \theta b$ for real $a, b \ge 0$ and
$0 \le \theta \le 1$. Where does this chapter use it? -/
@[book "exr:hip-lean"]
def HipLean : Prop :=
  ∀ a b θ : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ θ → θ ≤ 1 → a ^ (1 - θ) * b ^ θ ≤ (1 - θ) * a + θ * b

/-- Replace `sorry` by your proof. -/
theorem hipLean : HipLean := by
  sorry

end Math3.Exercises.N13
