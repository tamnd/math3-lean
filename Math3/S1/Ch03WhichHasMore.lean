/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Fintype.Card
import Math3.Core

/-!
# S1 Chapter 3: Which group has more?

To compare two groups, match them one to one: each thing of the second group gets a partner in
the first group, and no two things share a partner. The matching is an injective map from the
second group to the first. When some things of the first group have no partner, the first group
has more things.
-/

namespace Math3.S1

/-- **Proposition (Matching and counting agree).** Match two groups one to one. If the first group
has things left over, it has more things, and its number comes later when you count. Here the
matching sends each thing of the second group `B` to a different thing of the first group `A`,
and some thing of `A` is left over. -/
@[book "prop:match-more"]
theorem match_more {A B : Type*} [Fintype A] [Fintype B] (match_ : B → A)
    (one_to_one : Function.Injective match_) (left_over : ∃ a : A, ∀ b : B, match_ b ≠ a) :
    Fintype.card B < Fintype.card A := by
  refine Fintype.card_lt_of_injective_not_surjective match_ one_to_one ?_
  rintro onto
  obtain ⟨a, ha⟩ := left_over
  obtain ⟨b, hb⟩ := onto a
  exact ha b hb

end Math3.S1
