/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Group.Nat.Even
import Math3.Core

/-!
# G12 Lie Groups, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of G12 Lie Groups. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G12.Ch09WeylFormulas`.
-/

namespace Math3.Exercises.G12

/-- **Exercise (an integer dimension in Lean).** Show in Lean that `(a + 1)(b + 1)(a + b + 2)` is
even for all natural numbers `a` and `b`. So the dimension formula for `SU(3)` gives an
integer. -/
@[book "exr:wint-even"]
def WintEven : Prop :=
  ∀ a b : ℕ, Even ((a + 1) * (b + 1) * (a + b + 2))

/-- Replace `sorry` by your proof. -/
theorem wintEven : WintEven := by
  sorry

end Math3.Exercises.G12
