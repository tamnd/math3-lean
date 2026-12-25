/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Math3.Core

/-!
# N7 Functional Analysis, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of N7 Functional Analysis. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N7.Ch12Distributions`.
-/

namespace Math3.Exercises.N7

/-- **Exercise (two rules for seminorms in Lean).** In Lean with Mathlib, let `p : Seminorm ℝ E` on
a real vector space `E`. Prove `p (x + y) ≤ p x + p y` with `map_add_le_add p x y`, and prove `p 0 =
0`. -/
@[book "exr:lcvx-lean"]
def LcvxLean : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E),
    (∀ x y : E, p (x + y) ≤ p x + p y) ∧ p 0 = 0

/-- Replace `sorry` by your proof. -/
theorem lcvxLean : LcvxLean := by
  sorry

end Math3.Exercises.N7
