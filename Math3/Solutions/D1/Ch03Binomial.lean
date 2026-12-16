/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Vandermonde
import Math3.Exercises.D1.Ch03Binomial

/-!
# D1 Discrete Mathematics, Chapter 3: solutions

The solutions of the Lean exercises of Chapter 3 of D1 Discrete Mathematics, stated in
`Math3.Exercises.D1.Ch03Binomial`. Each proof here is complete.
-/

namespace Math3.Solutions.D1

/-- Solution of the exercise `exr:bin-lean`. Part 1 is `Nat.add_choose_eq`. Part 2 is
`Nat.four_pow_le_two_mul_self_mul_centralBinom` after rewriting `(2 * n).choose n` as
`n.centralBinom`. For part 3, the bound of part 2 says `binom(2n, n) ≥ 4 ^ n / (2n)`, and since
`2n < 2n + 1` this is stronger than `4 ^ n / (2n + 1)`. -/
@[book "exr:bin-lean"]
theorem binLean : Math3.Exercises.D1.BinLean := by
  refine ⟨fun m n k => Nat.add_choose_eq m n k, fun n hn => ?_, fun n hn => ?_⟩
  · rw [← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.four_pow_le_two_mul_self_mul_centralBinom n hn
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)

end Math3.Solutions.D1
