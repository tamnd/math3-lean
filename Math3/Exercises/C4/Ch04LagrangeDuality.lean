/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Math3.Core

/-!
# C4 Optimization, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of C4 Optimization. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C4.Ch04LagrangeDuality`.
-/

namespace Math3.Exercises.C4

/-- **Exercise (weak duality in Lean).** Prove in Lean, with Mathlib, weak duality
for one constraint: for `f, g : ℝ → ℝ`, `λ ≥ 0` and `x` with `g(x) ≤ 0`, if the values
`f(y) + λ g(y)` are bounded below, then `inf_y (f(y) + λ g(y)) ≤ f(x)`. Use `ciInf_le`. -/
@[book "exr:ldual-lean-weak"]
def LdualLeanWeak : Prop :=
  ∀ (f g : ℝ → ℝ) (lam x : ℝ), 0 ≤ lam → g x ≤ 0 →
    BddBelow (Set.range fun y => f y + lam * g y) → ⨅ y, (f y + lam * g y) ≤ f x

/-- Replace `sorry` by your proof. -/
theorem ldualLeanWeak : LdualLeanWeak := by
  sorry

end Math3.Exercises.C4
