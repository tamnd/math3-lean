/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C3.Ch10ArnoldiLanczos

/-!
# C3 Numerical Linear Algebra, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of C3 Numerical Linear Algebra, stated in
`Math3.Exercises.C3.Ch10ArnoldiLanczos`. The proof here is complete.
-/

namespace Math3.Solutions.C3

open Math3.Exercises.C3

/-- Solution of the exercise `exr:arn-lean-det`.
Expand the determinant of the `2 × 2` matrix with `Matrix.det_fin_two` and check each value. -/
@[book "exr:arn-lean-det"]
theorem arnLeanDet : ArnLeanDet := by
  delta ArnLeanDet
  rintro θ (rfl | rfl) <;> norm_num [Matrix.det_fin_two]

end Math3.Solutions.C3
