/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F5.Ch03PrimitiveRecursion

/-!
# F5 Computability, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of F5 Computability, stated in
`Math3.Exercises.F5.Ch03PrimitiveRecursion`. The proof here is complete.
-/

namespace Math3.Solutions.F5

open Math3.Exercises.F5

/-- Solution of the exercise `exr:prec-lean`. By the simp lemma `ack_three`,
`ack 3 2 = 2^5 - 3 = 29`. -/
@[book "exr:prec-lean"]
theorem precLean : PrecLean := by
  delta PrecLean
  simp

end Math3.Solutions.F5
