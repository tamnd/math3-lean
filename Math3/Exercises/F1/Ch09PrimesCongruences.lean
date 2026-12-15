/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Math3.Core

/-!
# F1 Proofs, Chapter 9: exercises

The Lean form of the exercises of Chapter 9 of F1 Proofs. Each exercise is a `def` of type `Prop`
that carries the label of the book, and next to it a stub with `sorry` for you to fill in. The
solutions are in `Math3.Solutions.F1.Ch09PrimesCongruences`.
-/

namespace Math3.Exercises.F1

/-- **Exercise (Euclid's proof in Lean).** For each `n` there is a prime `p > n`, namely the
least prime factor `(n.factorial + 1).minFac` of `n! + 1`. Fill the two gaps of the proof:
first that this number is prime, then that it is greater than `n`. -/
@[book "exr:pc-lean-euclid"]
def PcLeanEuclid : Prop :=
  ∀ n : ℕ, ∃ p, n < p ∧ p.Prime

/-- Replace `sorry` by your proof. -/
theorem pcLeanEuclid : PcLeanEuclid := by
  sorry

/-- The congruence of the exercise: `PcCongr n a b` says that `n ∣ b - a`. -/
def PcCongr (n a b : ℤ) : Prop :=
  n ∣ b - a

/-- **Exercise (congruence in Lean).** The book defines its own congruence and connects it to
Mathlib's `Int.ModEq`, written `a ≡ b [ZMOD n]`. Prove:

1. `PcCongr n a b ↔ a ≡ b [ZMOD n]`;
2. congruences can be added;
3. congruences can be multiplied. -/
@[book "exr:pc-lean-congr"]
def PcLeanCongr : Prop :=
  (∀ n a b : ℤ, PcCongr n a b ↔ a ≡ b [ZMOD n]) ∧
  (∀ n a b c d : ℤ, PcCongr n a b → PcCongr n c d → PcCongr n (a + c) (b + d)) ∧
  (∀ n a b c d : ℤ, PcCongr n a b → PcCongr n c d → PcCongr n (a * c) (b * d))

/-- Replace `sorry` by your proof. -/
theorem pcLeanCongr : PcLeanCongr := by
  sorry

end Math3.Exercises.F1
