/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C8.Ch02LagrangianMechanics

/-!
# C8 Classical Mechanics, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of C8 Classical Mechanics, stated in
`Math3.Exercises.C8.Ch02LagrangianMechanics`. The proof here is complete.
-/

namespace Math3.Solutions.C8

open Math3.Exercises.C8

/-- Solution of the exercise `exr:lagm-lean`.
The derivative of `v² / 2` comes from the power rule, and the one of `U(x)` from the chain rule. The
last step adds `v (-U'(x)) + U'(x) v = 0`. -/
@[book "exr:lagm-lean"]
theorem lagmLean : LagmLean := by
  delta LagmLean
  intro U U' x v hU hx hv t
  have hT := ((hv t).pow 2).div_const 2
  have hP := (hU (x t)).comp t (hx t)
  refine (hT.add hP).congr_deriv ?_
  push_cast
  ring

end Math3.Solutions.C8
