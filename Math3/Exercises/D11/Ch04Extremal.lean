/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Order.WellFounded
import Mathlib.Data.Finset.Basic
import Math3.Core

/-!
# D11 Olympiad Combinatorics, Chapter 4: exercises

The Lean form of the exercises of Chapter 4 of D11 Olympiad Combinatorics. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.D11.Ch04Extremal`.
-/

namespace Math3.Exercises.D11

/-- **Exercise (the extremal principle in Lean).** In Lean 4 with Mathlib, use
`Finset.exists_max_image` to prove that a nonempty finite set of real numbers has an element that
is at least every element. Then use `WellFounded.min` to state that every nonempty set of natural
numbers has a least element.

In Lean: the two parts, for a `Finset ℝ` and for a `Set ℕ`. -/
@[book "exr:xtr-lean"]
def XtrLean : Prop :=
  (∀ s : Finset ℝ, s.Nonempty → ∃ x ∈ s, ∀ y ∈ s, y ≤ x) ∧
    ∀ s : Set ℕ, s.Nonempty → ∃ m ∈ s, ∀ n ∈ s, m ≤ n

/-- Replace `sorry` by your proof. -/
theorem xtrLean : XtrLean := by
  sorry

end Math3.Exercises.D11
