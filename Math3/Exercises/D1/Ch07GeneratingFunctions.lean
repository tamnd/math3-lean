/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Rat.Defs
import Math3.Core

/-!
# D1 Discrete Mathematics, Chapter 7: exercises

The Lean form of the exercises of Chapter 7 of D1 Discrete Mathematics. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.D1.Ch07GeneratingFunctions`.
-/

namespace Math3.Exercises.D1

/-- **Exercise (the Catalan numbers in Lean).** In Mathlib, `catalan : ℕ → ℕ` is defined by the
rule `C_{n+1} = ∑_{k=0}^{n} C_k C_{n-k}`, which is the theorem `catalan_succ`. The theorem
`catalan_eq_centralBinom_div` says `catalan n = n.centralBinom / (n + 1)` for each `n : ℕ`, where
`Nat.centralBinom n` is `binom(2n, n)` and `/` is the division of natural numbers.

1. State the Catalan formula `C_n = binom(2n, n) / (n + 1)` for all `n` in Lean, and prove it from
   `catalan_eq_centralBinom_div`.
2. Prove `catalan 4 = 14`.
3. The division in `/` rounds down. Use `succ_mul_catalan_eq_centralBinom`, which says
   `(n + 1) * catalan n = n.centralBinom`, to explain why the rounding does not matter here.

In Lean: part 1 is the formula with the division of rational numbers, and part 3 says that the
division of `binom(2n, n)` by `n + 1` leaves the remainder 0. -/
@[book "exr:gf-catalan-lean"]
def DgfCatalanLean : Prop :=
  (∀ n : ℕ, (catalan n : ℚ) = (2 * n).choose n / (n + 1)) ∧ catalan 4 = 14 ∧
    ∀ n : ℕ, n.centralBinom % (n + 1) = 0

/-- Replace `sorry` by your proof. -/
theorem dgfCatalanLean : DgfCatalanLean := by
  sorry

end Math3.Exercises.D1
