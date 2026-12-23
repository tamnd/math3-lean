/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C6.Ch01LtiSystems

/-!
# C6 Signal Processing, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of C6 Signal Processing, stated in
`Math3.Exercises.C6.Ch01LtiSystems`. The proof here is complete.
-/

namespace Math3.Solutions.C6

open Math3.Exercises.C6

/-- Solution of the exercise `exr:ltis-lean-energy`. Each term is `(1/4)^n`, and the sum of the
geometric series is `(1 - 1/4)⁻¹ = 4/3`. -/
@[book "exr:ltis-lean-energy"]
theorem ltisLeanEnergy : LtisLeanEnergy := by
  delta LtisLeanEnergy
  have h : ∀ n : ℕ, ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
    intro n
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [tsum_congr h, tsum_geometric_of_norm_lt_one (by norm_num)]
  norm_num

end Math3.Solutions.C6
