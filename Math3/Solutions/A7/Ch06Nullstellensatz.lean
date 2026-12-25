/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A7.Ch06Nullstellensatz

/-!
# A7 Commutative Algebra, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of A7 Commutative Algebra, stated in
`Math3.Exercises.A7.Ch06Nullstellensatz`. The proof here is complete.
-/

namespace Math3.Solutions.A7

open Math3.Exercises.A7

open MvPolynomial

/-- Solution of the exercise `exr:nlst-lean`.
The hypothesis says that `f` lies in the vanishing ideal of the zero locus of `J`. The library
theorem rewrites this ideal as the radical of `J`, and membership in the radical means that a power
of `f` lies in `J`. -/
@[book "exr:nlst-lean"]
theorem nlstLean : NlstLean := by
  delta NlstLean
  intro k _ _ n J f hf
  have h : f ∈ vanishingIdeal k (zeroLocus k J) := fun a ha => hf a ha
  rw [vanishingIdeal_zeroLocus_eq_radical (K := k) J] at h
  exact h

end Math3.Solutions.A7
