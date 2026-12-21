/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D2.Ch04QAnalogues

/-!
# D2 Combinatorics, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of D2 Combinatorics, stated in
`Math3.Exercises.D2.Ch04QAnalogues`. The proof here is complete.
-/

namespace Math3.Solutions.D2

open Math3.Exercises.D2
open Finset Polynomial

/-- Solution of the exercise `exr:qan-alternating-sum`. Put `x = -1` in the q-binomial theorem
`Math3.D2.q_binomial_book`. The factor of the product for `i = 0` is 0. The two instances of
`Algebra ℤ ℤ[X]` that appear are equal, since this type has one element. -/
@[book "exr:qan-alternating-sum"]
theorem qanAlternatingSum : QanAlternatingSum :=
  fun n hn => by
    have h := Math3.D2.q_binomial_book (X : ℤ[X]) (-1) n
    have h0 : ∏ i ∈ range n, (1 + (X : ℤ[X]) ^ i * -1) = 0 :=
      Finset.prod_eq_zero (i := 0) (Finset.mem_range.2 (by omega)) (by simp)
    rw [h0] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    convert (show (-1 : ℤ[X]) ^ k * X ^ k.choose 2 * Math3.D2.gaussBook n k =
        X ^ k.choose 2 * aeval X (Math3.D2.gaussBook n k) * (-1) ^ k by
      rw [aeval_X_left_apply]
      ring) <;> exact Subsingleton.elim _ _

end Math3.Solutions.D2
