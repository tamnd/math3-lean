/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Polynomial.RationalRoot
import Math3.Core

/-!
# A7 Commutative Algebra, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of A7 Commutative Algebra. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A7.Ch05IntegralExtensions`.
-/

namespace Math3.Exercises.A7

/-- **Exercise (a unique factorization domain is integrally closed, in Lean).** In Mathlib an
integrally closed domain is `IsIntegrallyClosed`. Prove that a unique factorization domain is
integrally closed. -/
@[book "exr:intx-lean"]
def IntxLean : Prop :=
  ∀ (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R], IsIntegrallyClosed R

/-- Replace `sorry` by your proof. -/
theorem intxLean : IntxLean := by
  sorry

end Math3.Exercises.A7
