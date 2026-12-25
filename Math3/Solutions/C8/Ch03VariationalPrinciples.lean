/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C8.Ch03VariationalPrinciples

/-!
# C8 Classical Mechanics, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of C8 Classical Mechanics, stated in
`Math3.Exercises.C8.Ch03VariationalPrinciples`. The proof here is complete.
-/

namespace Math3.Solutions.C8

open Math3.Exercises.C8

/-- Solution of the exercise `exr:varp-lean-stationary`.
The derivative of a real function at a local minimum is `0`, and `IsLocalMin.hasDerivAt_eq_zero`
states this for `HasDerivAt`. -/
@[book "exr:varp-lean-stationary"]
theorem varpLeanStationary : VarpLeanStationary := by
  delta VarpLeanStationary
  intro E _ _ S q h d hmin hd
  exact hmin.hasDerivAt_eq_zero hd

end Math3.Solutions.C8
