/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C6.Ch02Sampling

/-!
# C6 Signal Processing, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of C6 Signal Processing, stated in
`Math3.Exercises.C6.Ch02Sampling`. The proof here is complete.
-/

namespace Math3.Solutions.C6

open Math3.Exercises.C6

/-- Solution of the exercise `exr:smpl-lean`. Mathlib proves the bound from `|sin x| ≤ |x|`, and
the third fact uses the definition of `Real.sinc` away from `0`. -/
@[book "exr:smpl-lean"]
theorem smplLean : SmplLean := by
  delta SmplLean
  refine ⟨Real.abs_sinc_le_one, Real.sinc_zero, fun n hn => ?_⟩
  have h : Real.pi * n ≠ 0 := mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hn)
  rw [Real.sinc_of_ne_zero h, mul_comm, Real.sin_int_mul_pi, zero_div]

end Math3.Solutions.C6
