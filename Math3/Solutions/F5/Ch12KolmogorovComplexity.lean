/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F5.Ch12KolmogorovComplexity

/-!
# F5 Computability, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of F5 Computability, stated in
`Math3.Exercises.F5.Ch12KolmogorovComplexity`. The proof here is complete.
-/

namespace Math3.Solutions.F5

open Math3.Exercises.F5

/-- Solution of the exercise `exr:kolm-lean`. By `Nat.geomSum_eq` the sum is
`(2^n - 1) / (2 - 1) = 2^n - 1`, and `2^n` is positive. -/
@[book "exr:kolm-lean"]
theorem kolmLean : KolmLean := by
  delta KolmLean
  intro n
  rw [Nat.geomSum_eq le_rfl n, show 2 - 1 = 1 from rfl, Nat.div_one]
  exact Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos

end Math3.Solutions.F5
