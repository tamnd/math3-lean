/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# S1 Chapter 7: Ten and some more: the numbers to 20

To add `a + b` past ten, split `b` into two parts: the part `10 - a` that makes ten with `a`,
and the part that is left. Then the sum is ten and the part that is left.
-/

namespace Math3.S1

/-- **Proposition (Make ten).** When a sum is more than ten, first add the part of the second
number that makes ten with the first number. Then add the part that is left. For example,
`8 + 5 = 8 + 2 + 3 = 10 + 3 = 13`. Here the first number `a` is at most ten, the part
`10 - a` makes ten with `a`, it fits in `b`, and the sum is ten and the rest of `b`. -/
@[book "prop:make-ten"]
theorem make_ten {a b : ℕ} (ha : a ≤ 10) (h : 10 < a + b) :
    a + (10 - a) = 10 ∧ 10 - a ≤ b ∧ a + b = a + (10 - a) + (b - (10 - a)) ∧
      a + b = 10 + (b - (10 - a)) := by
  omega

end Math3.S1
