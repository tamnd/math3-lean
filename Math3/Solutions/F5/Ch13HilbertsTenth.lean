/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F5.Ch13HilbertsTenth

/-!
# F5 Computability, Chapter 13: solutions

The solution of the Lean exercise of Chapter 13 of F5 Computability, stated in
`Math3.Exercises.F5.Ch13HilbertsTenth`. The proof here is complete.
-/

namespace Math3.Solutions.F5

open Math3.Exercises.F5

/-- Solution of the exercise `exr:mrdp-lean`. The first part is a computation. For `a = 2` the
number `d = a^2 - 1` is `3`, so the second part is `Pell.pell_eq`. -/
@[book "exr:mrdp-lean"]
theorem mrdpLean : MrdpLean := by
  delta MrdpLean
  refine ⟨by norm_num, fun n => ?_⟩
  rw [sq, sq, ← mul_assoc]
  exact Pell.pell_eq one_lt_two n

end Math3.Solutions.F5
