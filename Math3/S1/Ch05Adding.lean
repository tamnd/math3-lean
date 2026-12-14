/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# S1 Chapter 5: Putting together: adding

Two facts of adding whole numbers: the order of the two numbers does not change the sum, and
adding zero changes nothing.
-/

namespace Math3.S1

/-- **Proposition (Add in any order).** When you add two numbers, you get the same sum in either
order. For example, `2 + 5` and `5 + 2` are both 7. -/
@[book "prop:add-any-order"]
theorem add_any_order (a b : ℕ) : a + b = b + a :=
  Nat.add_comm a b

/-- **Proposition (Adding zero).** When you add zero to a number, the sum is the same number. For
example, `4 + 0 = 4` and `0 + 4 = 4`. -/
@[book "prop:add-zero"]
theorem add_zero_both (a : ℕ) : a + 0 = a ∧ 0 + a = a :=
  ⟨Nat.add_zero a, Nat.zero_add a⟩

end Math3.S1
