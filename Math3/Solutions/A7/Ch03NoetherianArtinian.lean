/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A7.Ch03NoetherianArtinian

/-!
# A7 Commutative Algebra, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of A7 Commutative Algebra, stated in
`Math3.Exercises.A7.Ch03NoetherianArtinian`. The proof here is complete.
-/

namespace Math3.Solutions.A7

open Math3.Exercises.A7

/-- Solution of the exercise `exr:nart-lean`.
Here `Ring.KrullDimLE 0 R` says that every prime of `R` is maximal, the second condition of
`thm:nart-akizuki`. -/
@[book "exr:nart-lean"]
theorem nartLean : NartLean := by
  delta NartLean
  intro R _
  exact isArtinianRing_iff_isNoetherianRing_krullDimLE_zero

end Math3.Solutions.A7
