/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Math3.Exercises.D1.Ch07GeneratingFunctions

/-!
# D1 Discrete Mathematics, Chapter 7: solutions

The solutions of the Lean exercises of Chapter 7 of D1 Discrete Mathematics, stated in
`Math3.Exercises.D1.Ch07GeneratingFunctions`. Each proof here is complete.
-/

namespace Math3.Solutions.D1

/-- Solution of the exercise `exr:gf-catalan-lean`. For part 1, `succ_mul_catalan_eq_centralBinom`
gives `(n + 1) C_n = binom(2n, n)` in `ℕ`, and the cast to `ℚ` lets us divide by `n + 1`. For
part 2, `binom(8, 4) = 70` and `70 / 5 = 14`, which `decide` computes. For part 3, the same
theorem says that `n + 1` divides `binom(2n, n)` with the quotient `catalan n`, so the remainder
is 0 and the division of natural numbers gives the same result as the division of rational
numbers. -/
@[book "exr:gf-catalan-lean"]
theorem dgfCatalanLean : Math3.Exercises.D1.DgfCatalanLean := by
  refine ⟨fun n => ?_, ?_, fun n => ?_⟩
  · have h := succ_mul_catalan_eq_centralBinom n
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    have hq : ((n : ℚ) + 1) * catalan n = (2 * n).choose n := by exact_mod_cast h
    rw [eq_div_iff (by positivity)]
    linarith
  · rw [catalan_eq_centralBinom_div]
    decide
  · exact Nat.mod_eq_zero_of_dvd ⟨catalan n, (succ_mul_catalan_eq_centralBinom n).symm⟩

end Math3.Solutions.D1
