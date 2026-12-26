/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.NormNum
import Math3.Exercises.C3.Ch05SingularValueDecomposition

/-!
# C3 Numerical Linear Algebra, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of C3 Numerical Linear Algebra, stated in
`Math3.Exercises.C3.Ch05SingularValueDecomposition`. The proof here is complete.
-/

namespace Math3.Solutions.C3

open Math3.Exercises.C3

/-- Solution of the exercise `exr:svdc-lean`.
`Matrix.mul_fin_two` writes the product entry by entry and `Matrix.det_fin_two_of` gives
`25 · 25 - 20 · 20 = 225`; `norm_num` evaluates the numbers. -/
@[book "exr:svdc-lean"]
theorem svdcLean : SvdcLean := by
  delta SvdcLean
  constructor
  · rw [Matrix.mul_fin_two]
    norm_num
  · rw [Matrix.det_fin_two_of]
    norm_num

end Math3.Solutions.C3
