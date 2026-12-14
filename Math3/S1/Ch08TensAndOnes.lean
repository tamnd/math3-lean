/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.Digits.Defs
import Math3.Core

/-!
# S1 Chapter 8: Tens and ones

A number with two digits is some tens and some ones, with fewer than ten ones. Mathlib writes
the digits of `n` in base 10 as the list `Nat.digits 10 n`, with the ones digit first.
-/

namespace Math3.S1

/-- **Proposition (Tens and ones).** Every number from 10 to 99 is some tens and some ones, with
fewer than ten ones. The left digit is the number of tens, and the right digit is the number of
ones. For example, `34 = 30 + 4`. Here `n / 10` is the number of tens and `n % 10` the number of
ones; they are the only such split, and they are the two digits of `n` (the list of digits
starts with the ones digit). -/
@[book "prop:tens-and-ones"]
theorem tens_and_ones {n : ℕ} (h10 : 10 ≤ n) (h99 : n ≤ 99) :
    n = 10 * (n / 10) + n % 10 ∧ n % 10 < 10 ∧
      (∀ tens ones : ℕ, ones < 10 → n = 10 * tens + ones → tens = n / 10 ∧ ones = n % 10) ∧
      Nat.digits 10 n = [n % 10, n / 10] := by
  refine ⟨by omega, by omega, fun tens ones h1 h2 => by omega, ?_⟩
  have h3 : n / 10 / 10 = 0 := by omega
  have h4 : n / 10 % 10 = n / 10 := by omega
  rw [Nat.digits_def' (by decide) (by omega), Nat.digits_def' (by decide) (by omega), h3,
    Nat.digits_zero, h4]

/-- **Proposition (Compare the tens first).** To compare two numbers with two digits, compare the
tens first. The number with more tens is greater. If the tens are the same, the number with more
ones is greater. -/
@[book "prop:compare-tens-first"]
theorem compare_tens_first {t₁ o₁ t₂ o₂ : ℕ} (h₁ : o₁ < 10) (h₂ : o₂ < 10) :
    (t₁ < t₂ → 10 * t₁ + o₁ < 10 * t₂ + o₂) ∧
      (t₁ = t₂ → o₁ < o₂ → 10 * t₁ + o₁ < 10 * t₂ + o₂) := by
  omega

end Math3.S1
