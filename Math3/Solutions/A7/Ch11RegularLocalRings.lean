/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A7.Ch11RegularLocalRings

/-!
# A7 Commutative Algebra, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of A7 Commutative Algebra, stated in
`Math3.Exercises.A7.Ch11RegularLocalRings`. The proof here is complete.
-/

namespace Math3.Solutions.A7

open Math3.Exercises.A7

open IsLocalRing

/-- Solution of the exercise `exr:rlr-lean`.
Mathlib has the statement for every Noetherian local ring. The proof on paper is part 1 of
`prop:rlr-dim-edim`. The number of generators of the maximal ideal is `0` exactly when this ideal is
`0`, and this says that `R` is a field. -/
@[book "exr:rlr-lean"]
theorem rlrLean : RlrLean := by
  delta RlrLean
  intro R _ _ _
  exact finrank_cotangentSpace_eq_zero_iff

end Math3.Solutions.A7
