/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Math3.Core

/-!
# G12 Lie Groups, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of G12 Lie Groups. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G12.Ch10Classification`.
-/

namespace Math3.Exercises.G12

open Quaternion

/-- **Exercise (the norm of quaternions is multiplicative).** Show that the norm of quaternions
is multiplicative. Conclude that a product of two sums of four squares of integers is such a sum.
Prove the first statement in Lean. -/
@[book "exr:ccls-lean"]
def CclsLean : Prop :=
  ∀ a b : ℍ[ℝ], normSq (a * b) = normSq a * normSq b

/-- Replace `sorry` by your proof. -/
theorem cclsLean : CclsLean := by
  sorry

end Math3.Exercises.G12
