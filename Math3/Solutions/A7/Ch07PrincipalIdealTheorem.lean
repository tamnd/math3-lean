/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A7.Ch07PrincipalIdealTheorem

/-!
# A7 Commutative Algebra, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of A7 Commutative Algebra, stated in
`Math3.Exercises.A7.Ch07PrincipalIdealTheorem`. The proof here is complete.
-/

namespace Math3.Solutions.A7

open Math3.Exercises.A7

/-- Solution of the exercise `exr:kpit-lean`.
The ideal `Ideal.span {x}` is principal, and Mathlib finds this instance. The theorem
`Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes` is `thm:kpit-principal`. -/
@[book "exr:kpit-lean"]
theorem kpitLean : KpitLean := by
  delta KpitLean
  intro R _ _ x p hp
  exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp

end Math3.Solutions.A7
