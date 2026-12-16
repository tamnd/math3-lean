/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Math3.Core

/-!
# D1 Discrete Mathematics, Chapter 3: exercises

The Lean form of the exercises of Chapter 3 of D1 Discrete Mathematics. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.D1.Ch03Binomial`.
-/

namespace Math3.Exercises.D1

open Finset

/-- **Exercise (binomial coefficients in Lean).** In Lean with Mathlib, `Nat.choose n k` is
`binom(n, k)` and `Nat.centralBinom n` is `binom(2n, n)`. The theorem `Nat.add_choose_eq` says
that `(m + n).choose k = ∑ ij ∈ Finset.antidiagonal k, m.choose ij.1 * n.choose ij.2`. Here the
sum runs over the pairs `(i, j)` with `i + j = k`. The theorem
`Nat.four_pow_le_two_mul_self_mul_centralBinom` says that `4 ^ n ≤ 2 * n * n.centralBinom` for
`0 < n`.

1. State Vandermonde's identity in Lean with the antidiagonal sum, and prove it.
2. State the bound `4 ^ n ≤ 2n binom(2n, n)` for `n > 0` with `(2 * n).choose n`, and prove it.
   (The lemma `Nat.centralBinom_eq_two_mul_choose` says that
   `n.centralBinom = (2 * n).choose n`.)
3. Is the bound of part 2 stronger or weaker than the lower bound `4 ^ n / (2n + 1)` of the
   chapter?

In Lean: part 3 is the answer "stronger", in the form `4 ^ n / (2n + 1) < 4 ^ n / (2n)` for
`n > 0`. -/
@[book "exr:bin-lean"]
def BinLean : Prop :=
  (∀ m n k : ℕ, (m + n).choose k = ∑ ij ∈ antidiagonal k, m.choose ij.1 * n.choose ij.2) ∧
  (∀ n : ℕ, 0 < n → 4 ^ n ≤ 2 * n * (2 * n).choose n) ∧
  ∀ n : ℕ, 0 < n → (4 : ℝ) ^ n / (2 * n + 1) < 4 ^ n / (2 * n)

/-- Replace `sorry` by your proof. -/
theorem binLean : BinLean := by
  sorry

end Math3.Exercises.D1
