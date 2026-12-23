/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C6.Ch09Sparse

/-!
# C6 Signal Processing, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of C6 Signal Processing, stated in
`Math3.Exercises.C6.Ch09Sparse`. The proof here is complete.
-/

namespace Math3.Solutions.C6

open Math3.Exercises.C6

/-- Solution of the exercise `exr:sprs-lean`. Mathlib has the inequality for finite sums over a set
as `sq_sum_le_card_mul_sum_sq`. It is the Cauchy-Schwarz inequality with a vector of ones, and
the chapter uses it in the step of the uncertainty principle and in the proof of the Welch
bound. -/
@[book "exr:sprs-lean"]
theorem sprsLean : SprsLean := by
  delta SprsLean
  intro n x
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)

end Math3.Solutions.C6
