/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D1.Ch05InclusionExclusion

/-!
# D1 Discrete Mathematics, Chapter 5: solutions

The solutions of the Lean exercises of Chapter 5 of D1 Discrete Mathematics, stated in
`Math3.Exercises.D1.Ch05InclusionExclusion`. Each proof here is complete.
-/

namespace Math3.Solutions.D1

/-- Solution of the exercise `exr:ie-totient-lean`. For part 1, `Nat.totient_prime_pow` gives
`φ (2 ^ 3) = 2 ^ (3 - 1) * (2 - 1)`, and `simpa` computes both sides. For part 2, the rewrites
turn `p ^ (a - 1) * (p - 1)` into `p ^ (a - 1) * p - p ^ (a - 1)` and then into
`p ^ a - p ^ (a - 1)`. -/
@[book "exr:ie-totient-lean"]
theorem ieTotientLean : Math3.Exercises.D1.IeTotientLean := by
  refine ⟨?_, fun p a hp ha => ?_⟩
  · simpa using Nat.totient_prime_pow Nat.prime_two (show 0 < 3 by norm_num)
  · rw [Nat.totient_prime_pow hp ha, Nat.mul_sub_one, pow_sub_one_mul (by omega : a ≠ 0)]

end Math3.Solutions.D1
