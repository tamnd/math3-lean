/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# S1 Chapter 2: Zero, one, two, up to ten

The numbers come in the order of counting. The next number after `n` is the least number that
comes after `n`; no number sits between `n` and the next number.
-/

namespace Math3.S1

/-- **Proposition (One more is the next number).** One more than a number is the next number
when you count. One less than a number is the number before it when you count. That is, `n + 1`
comes after `n` with no number between them, and, when `n` is not zero, `n - 1` comes before `n`
with no number between them. -/
@[book "prop:one-more-next"]
theorem one_more_next (n : ℕ) :
    (n < n + 1 ∧ ¬∃ m, n < m ∧ m < n + 1) ∧
      (0 < n → n - 1 < n ∧ ¬∃ m, n - 1 < m ∧ m < n) := by
  refine ⟨⟨by omega, ?_⟩, fun h => ⟨by omega, ?_⟩⟩ <;>
  · rintro ⟨m, h1, h2⟩
    omega

end Math3.S1
