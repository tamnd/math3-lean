/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Math3.Core

/-!
# C4 Optimization, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of C4 Optimization. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C4.Ch06GradientDescent`.
-/

namespace Math3.Exercises.C4

/-- **Exercise (one step of gradient descent in Lean).** A step `g / L` against the slope `g`
lowers the quadratic upper bound of the one step bound by `g² / (2L)`. Prove it in Lean with
`field_simp` and `ring`: for `L > 0`, `f - g (g / L) + (L / 2) (g / L)² = f - g² / (2L)`. -/
@[book "exr:gdes-lean-step"]
def GdesLeanStep : Prop :=
  ∀ f g L : ℝ, 0 < L → f - g * (g / L) + L / 2 * (g / L) ^ 2 = f - g ^ 2 / (2 * L)

/-- Replace `sorry` by your proof. -/
theorem gdesLeanStep : GdesLeanStep := by
  sorry

end Math3.Exercises.C4
