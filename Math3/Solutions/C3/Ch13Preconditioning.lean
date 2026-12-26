/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.LinearCombination
import Math3.Exercises.C3.Ch13Preconditioning

/-!
# C3 Numerical Linear Algebra, Chapter 13: solutions

The solution of the Lean exercise of Chapter 13 of C3 Numerical Linear Algebra, stated in
`Math3.Exercises.C3.Ch13Preconditioning`. The proof here is complete.
-/

namespace Math3.Solutions.C3

open Math3.Exercises.C3

/-- Solution of the exercise `exr:pcd-lean`.
Expand the square; the only fact needed is `√5 ^ 2 = 5`, which is `Real.sq_sqrt`. -/
@[book "exr:pcd-lean"]
theorem pcdLean : PcdLean := by
  delta PcdLean
  have h : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * h

end Math3.Solutions.C3
