/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F5.Ch04PartialRecursive

/-!
# F5 Computability, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of F5 Computability, stated in
`Math3.Exercises.F5.Ch04PartialRecursive`. The proof here is complete.
-/

namespace Math3.Solutions.F5

open Math3.Exercises.F5

/-- Solution of the exercise `exr:murec-lean`. The function is the successor of the product of the
identity with itself, so it is primitive recursive, and so computable. -/
@[book "exr:murec-lean"]
theorem murecLean : MurecLean := by
  delta MurecLean
  exact (Primrec.succ.comp (Primrec.nat_mul.comp Primrec.id Primrec.id)).to_comp

end Math3.Solutions.F5
