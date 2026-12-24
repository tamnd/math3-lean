/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Math3.Exercises.C4.Ch08NewtonQuasiNewton

/-!
# C4 Optimization, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of C4 Optimization, stated in
`Math3.Exercises.C4.Ch08NewtonQuasiNewton`. The proof here is complete.
-/

namespace Math3.Solutions.C4

open Math3.Exercises.C4

/-- Solution of the exercise `exr:qnwt-lean-newton-linear`.
Clear the denominator, which is nonzero since `a ≠ 0`, and then compare the polynomials. -/
@[book "exr:qnwt-lean-newton-linear"]
theorem qnwtLeanNewtonLinear : QnwtLeanNewtonLinear := by
  delta QnwtLeanNewtonLinear
  intro a b x ha
  field_simp
  ring

end Math3.Solutions.C4
