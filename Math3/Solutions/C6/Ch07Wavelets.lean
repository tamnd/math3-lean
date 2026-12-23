/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C6.Ch07Wavelets

/-!
# C6 Signal Processing, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of C6 Signal Processing, stated in
`Math3.Exercises.C6.Ch07Wavelets`. The proof here is complete.
-/

namespace Math3.Solutions.C6

open Math3.Exercises.C6

/-- Solution of the exercise `exr:wvlt-lean`. The square of `√2` is `2`, and the rest is a
polynomial identity. -/
@[book "exr:wvlt-lean"]
theorem wvltLean : WvltLean := by
  delta WvltLean
  intro a b
  have h : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [div_pow, div_pow, h]
  ring

end Math3.Solutions.C6
