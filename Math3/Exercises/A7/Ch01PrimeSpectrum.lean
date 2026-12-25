/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Nilpotent.Lemmas
import Math3.Core

/-!
# A7 Commutative Algebra, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of A7 Commutative Algebra. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A7.Ch01PrimeSpectrum`.
-/

namespace Math3.Exercises.A7

/-- **Exercise (the nilradical in Lean).** In Mathlib the nilradical of a commutative ring `R` is
`nilradical R`, and `sInf` of a set of ideals is their intersection. Prove `thm:prsp-nilradical` in
this form with `nilradical_eq_sInf`. -/
@[book "exr:prsp-lean"]
def PrspLean : Prop :=
  ∀ (R : Type*) [CommRing R], nilradical R = sInf {J : Ideal R | J.IsPrime}

/-- Replace `sorry` by your proof. -/
theorem prspLean : PrspLean := by
  sorry

end Math3.Exercises.A7
