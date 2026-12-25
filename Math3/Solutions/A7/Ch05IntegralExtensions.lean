/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A7.Ch05IntegralExtensions

/-!
# A7 Commutative Algebra, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of A7 Commutative Algebra, stated in
`Math3.Exercises.A7.Ch05IntegralExtensions`. The proof here is complete.
-/

namespace Math3.Solutions.A7

open Math3.Exercises.A7

/-- Solution of the exercise `exr:intx-lean`.
The library proves the statement as the instance `UniqueFactorizationMonoid.instIsIntegrallyClosed`.
-/
@[book "exr:intx-lean"]
theorem intxLean : IntxLean := by
  delta IntxLean
  intro R _ _ _
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

end Math3.Solutions.A7
