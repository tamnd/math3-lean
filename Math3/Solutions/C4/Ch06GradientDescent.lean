/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Math3.Exercises.C4.Ch06GradientDescent

/-!
# C4 Optimization, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of C4 Optimization, stated in
`Math3.Exercises.C4.Ch06GradientDescent`. The proof here is complete.
-/

namespace Math3.Solutions.C4

open Math3.Exercises.C4

/-- Solution of the exercise `exr:gdes-lean-step`.
Clear the denominators, which are nonzero since `L > 0`, and then compare the polynomials. -/
@[book "exr:gdes-lean-step"]
theorem gdesLeanStep : GdesLeanStep := by
  delta GdesLeanStep
  intro f g L hL
  have hL' : L ≠ 0 := hL.ne'
  field_simp
  ring

end Math3.Solutions.C4
