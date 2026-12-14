/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.IntervalCases
import Math3.Core

/-!
# S1 Chapter 4: Ways to make ten

Ten splits into two parts in exactly eleven ways, when the order of the parts counts.
-/

namespace Math3.S1

/-- **Proposition (The ten pairs).** The ten pairs are 10 and 0, 9 and 1, 8 and 2, 7 and 3, 6
and 4, 5 and 5, and the same pairs in the other order. There are no other ways to make ten with
two numbers. -/
@[book "prop:ten-pairs"]
theorem ten_pairs (a b : ℕ) :
    a + b = 10 ↔ (a, b) ∈ ({(10, 0), (9, 1), (8, 2), (7, 3), (6, 4), (5, 5), (4, 6), (3, 7),
      (2, 8), (1, 9), (0, 10)} : Finset (ℕ × ℕ)) := by
  constructor
  · intro h
    have ha : a ≤ 10 := by omega
    obtain rfl : b = 10 - a := by omega
    interval_cases a <;> simp
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h <;> omega

end Math3.S1
