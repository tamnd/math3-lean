/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Math3.Exercises.N5.Ch03Cauchy

/-!
# N5 Complex Analysis, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of N5 Complex Analysis, stated in
`Math3.Exercises.N5.Ch03Cauchy`. The proof here is complete.
-/

namespace Math3.Solutions.N5

open Math3.Exercises.N5

/-- Solution of the exercise `exr:cint-lean`. The first part is
`circleIntegral.integral_sub_center_inv` with the radius `1 ≠ 0`. The second part is
`circleIntegral.integral_sub_zpow_of_ne` with the exponent `2 ≠ -1`. It needs no condition on
`R`: for `n ≠ -1` the function `(z - c)^n` has a primitive on `ℂ` without `c`, and for
`R = 0` the circle is a point and the integral is `0`. -/
@[book "exr:cint-lean"]
theorem cintLean : CintLean :=
  ⟨fun c => circleIntegral.integral_sub_center_inv c one_ne_zero,
    fun c R => circleIntegral.integral_sub_zpow_of_ne (by norm_num) c c R⟩

end Math3.Solutions.N5
