/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Math3.Core

/-!
# S1 Chapter 1: How many are there?

A count gives one number word to each thing of a group: the words one, two, ..., n, each used
once, and each thing gets exactly one word. So a count of a group `s` in `n` words is a bijection
from `Fin n`, the first `n` number words, to the things of `s`. The order of the count is the
bijection. Two counts of the same group, in any two orders, end on the same number.
-/

namespace Math3.S1

/-- **Proposition (Count in any order).** You can count the things in a group in any order. You
always get the same number. A count of the group `s` with `m` words and a count of the same group
with `n` words, in any orders, give `m = n`. -/
@[book "prop:count-any-order"]
theorem count_any_order {α : Type*} (s : Finset α) {m n : ℕ} (first : Fin m ≃ s)
    (second : Fin n ≃ s) : m = n := by
  simpa using Fintype.card_congr (first.trans second.symm)

end Math3.S1
