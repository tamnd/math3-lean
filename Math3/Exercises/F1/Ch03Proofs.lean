/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Ring.Int.Parity
import Math3.Core

/-!
# F1 Proofs, Chapter 3: exercises

The Lean form of the exercises of Chapter 3 of F1 Proofs. Each exercise is a `def` of type `Prop`
that carries the label of the book, and next to it a stub with `sorry` for you to fill in. The
solutions are in `Math3.Solutions.F1.Ch03Proofs`.
-/

namespace Math3.Exercises.F1

/-- **Exercise (sum of two even integers).** Show that the sum of two even integers is even. -/
@[book "exr:sum-of-two-evens"]
def SumOfTwoEvens : Prop :=
  ∀ m n : ℤ, Even m → Even n → Even (m + n)

/-- Replace `sorry` by your proof. -/
theorem sumOfTwoEvens : SumOfTwoEvens := by
  sorry

/-- **Exercise (change one line).** Change the statement and one other line of the first listing
so that the proof shows:

1. the difference `m - n` of two odd integers is even;
2. the number `m + n + 4` is even when `m` and `n` are odd. -/
@[book "exr:pf-lean-change-line"]
def PfLeanChangeLine : Prop :=
  (∀ m n : ℤ, Odd m → Odd n → Even (m - n)) ∧
  (∀ m n : ℤ, Odd m → Odd n → Even (m + n + 4))

/-- Replace `sorry` by your proof. -/
theorem pfLeanChangeLine : PfLeanChangeLine := by
  sorry

/-- **Exercise (parity in Lean).** Complete each proof:

1. if `n` is odd, then `n + 2` is odd;
2. if `n` is even, then `n * n` is even;
3. for each integer `n`, the number `2 * n + 7` is odd. -/
@[book "exr:pf-lean-parity"]
def PfLeanParity : Prop :=
  (∀ n : ℤ, Odd n → Odd (n + 2)) ∧
  (∀ n : ℤ, Even n → Even (n * n)) ∧
  ∀ n : ℤ, Odd (2 * n + 7)

/-- Replace `sorry` by your proof. -/
theorem pfLeanParity : PfLeanParity := by
  sorry

end Math3.Exercises.F1
