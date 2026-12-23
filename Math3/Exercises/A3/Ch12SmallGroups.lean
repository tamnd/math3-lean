/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A3.Ch12SmallGroups

/-!
# A3 Groups, Chapter 12: exercises

The Lean form of some exercises of Chapter 12 of A3 Groups. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.A3.Ch12SmallGroups`.
-/

namespace Math3.Exercises.A3

open Math3.A3

/-- **Exercise (order nine).** Let `G` be a group of order 9 with no element of order 9. Show that
`G` is abelian. -/
@[book "exr:cls-order-nine"]
def ClsOrderNine : Prop :=
  ∀ (G : Type) [Group G], Nat.card G = 9 → (∀ g : G, orderOf g ≠ 9) →
    ∀ a b : G, a * b = b * a

/-- Replace `sorry` by your proof. -/
theorem clsOrderNine : ClsOrderNine := by
  sorry

/-- **Exercise (order 21).** Show that `2` has order 3 in the unit group `U(7)`.

Partial: This is a piece of task 1. That `φ` is a homomorphism, that `G` is not abelian, and tasks 2
and 3 are left out. -/
def ClsOrder21 : Prop :=
  ∀ u : (ZMod 7)ˣ, (u : ZMod 7) = 2 → orderOf u = 3

/-- Replace `sorry` by your proof. -/
theorem clsOrder21 : ClsOrder21 := by
  sorry

/-- **Exercise (order 2p).** Let `p` be an odd prime and `G` a group of order `2p` with exactly one
element of order 2. Show that `G` is cyclic.

Partial: This is the last task, that `G` is cyclic. That there are either one or `p` elements of
order 2, and that the element of order 2 is central, are not proved in Lean. -/
@[book "exr:cls-two-p"]
def ClsTwoP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G], p ≠ 2 → Nat.card G = 2 * p →
    (∃! x : G, orderOf x = 2) → IsCyclic G

/-- Replace `sorry` by your proof. -/
theorem clsTwoP : ClsTwoP := by
  sorry

end Math3.Exercises.A3
