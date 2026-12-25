/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C4.Ch09InteriorPoint

/-!
# C4 Optimization, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of C4 Optimization, stated in
`Math3.Exercises.C4.Ch09InteriorPoint`. The proof here is complete.
-/

namespace Math3.Solutions.C4

open Math3.Exercises.C4

/-- Solution of the exercise `exr:ipm-lean-neg-log`.
The negation of a strictly concave function is strictly convex, by
`StrictConcaveOn.neg`. -/
@[book "exr:ipm-lean-neg-log"]
theorem ipmLeanNegLog : IpmLeanNegLog := by
  delta IpmLeanNegLog
  exact strictConcaveOn_log_Ioi.neg

end Math3.Solutions.C4
