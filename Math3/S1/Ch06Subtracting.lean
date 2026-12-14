/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# S1 Chapter 6: Taking away: subtracting

Taking away is subtraction of whole numbers. A whole and its two parts give one addition fact
and two subtraction facts.
-/

namespace Math3.S1

/-- **Proposition (Take away zero, take away all).** When you take away zero from a number, the
number stays the same: `5 - 0 = 5`. When you take away a number from itself, nothing is left:
`5 - 5 = 0`. -/
@[book "prop:subtract-zero"]
theorem subtract_zero_all (a : ℕ) : a - 0 = a ∧ a - a = 0 :=
  ⟨Nat.sub_zero a, Nat.sub_self a⟩

/-- **Proposition (A fact family).** If two parts make a whole, then the whole take away one part
gives the other part. For example, `3 + 4 = 7`, so `7 - 3 = 4` and `7 - 4 = 3`. -/
@[book "prop:fact-family"]
theorem fact_family {a b whole : ℕ} (h : a + b = whole) : whole - a = b ∧ whole - b = a := by
  omega

end Math3.S1
