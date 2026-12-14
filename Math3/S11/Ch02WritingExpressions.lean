/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# S11 Chapter 2: Writing expressions

Two facts about whole numbers that a letter proves for all of them at once: odd plus odd is
even, and three consecutive integers add up to 3 times the middle one.
-/

namespace Math3.S11

/-- **Proposition (The sum of two odd numbers is even).** If you add two odd numbers, the sum
is even. -/
@[book "prop:wri-odd-sum"]
theorem even_add_of_odd {m n : ℤ} (hm : Odd m) (hn : Odd n) : Even (m + n) :=
  hm.add_odd hn

/-- **Proposition (Three consecutive integers).** The sum of three consecutive integers is 3
times the middle one. So the sum is a multiple of 3. -/
@[book "prop:wri-three-consecutive"]
theorem sum_three_consecutive (n : ℤ) :
    (n - 1) + n + (n + 1) = 3 * n ∧ 3 ∣ (n - 1) + n + (n + 1) :=
  ⟨by ring, ⟨n, by ring⟩⟩

end Math3.S11
