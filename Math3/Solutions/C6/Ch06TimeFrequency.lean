/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C6.Ch06TimeFrequency

/-!
# C6 Signal Processing, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of C6 Signal Processing, stated in
`Math3.Exercises.C6.Ch06TimeFrequency`. The proof here is complete.
-/

namespace Math3.Solutions.C6

open Math3.Exercises.C6

/-- Solution of the exercise `exr:tfrq-lean`. The square of `√3` is `3`, and the rest is a
polynomial identity. -/
@[book "exr:tfrq-lean"]
theorem tfrqLean : TfrqLean := by
  delta TfrqLean
  intro x y
  have h : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  linear_combination y ^ 2 / 2 * h

end Math3.Solutions.C6
