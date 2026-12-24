/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Math3.Core

/-!
# C4 Optimization, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of C4 Optimization. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C4.Ch03OptimalityKkt`.
-/

namespace Math3.Exercises.C4

/-- **Exercise (Fermat's rule in Lean).** Prove in Lean, with Mathlib, that if `a`
is a local minimum of `f : ℝ → ℝ`, then `f'(a) = 0`. Mathlib's `deriv f a` is `0` when `f` is not
differentiable at `a`. Use `IsLocalMin.deriv_eq_zero`. -/
@[book "exr:kkt-lean-fermat"]
def KktLeanFermat : Prop :=
  ∀ (f : ℝ → ℝ) (a : ℝ), IsLocalMin f a → deriv f a = 0

/-- Replace `sorry` by your proof. -/
theorem kktLeanFermat : KktLeanFermat := by
  sorry

end Math3.Exercises.C4
