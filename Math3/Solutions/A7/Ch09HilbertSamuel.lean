/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A7.Ch09HilbertSamuel

/-!
# A7 Commutative Algebra, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of A7 Commutative Algebra, stated in
`Math3.Exercises.A7.Ch09HilbertSamuel`. The proof here is complete.
-/

namespace Math3.Solutions.A7

open Math3.Exercises.A7

/-- Solution of the exercise `exr:hsam-lean`.
The statement is in the library, for the polynomial `Polynomial.hilbertPoly p d`. -/
@[book "exr:hsam-lean"]
theorem hsamLean : HsamLean := by
  delta HsamLean
  intro F _ _ p d
  exact Polynomial.existsUnique_hilbertPoly p d

end Math3.Solutions.A7
