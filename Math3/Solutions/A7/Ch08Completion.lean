/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A7.Ch08Completion

/-!
# A7 Commutative Algebra, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of A7 Commutative Algebra, stated in
`Math3.Exercises.A7.Ch08Completion`. The proof here is complete.
-/

namespace Math3.Solutions.A7

open Math3.Exercises.A7

/-- Solution of the exercise `exr:acmp-lean`.
Mathlib has the theorem for local rings, as `Ideal.iInf_pow_eq_bot_of_isLocalRing`. -/
@[book "exr:acmp-lean"]
theorem acmpLean : AcmpLean := by
  delta AcmpLean
  intro R _ _ _ I h
  exact I.iInf_pow_eq_bot_of_isLocalRing h

end Math3.Solutions.A7
