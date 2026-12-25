/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Math3.Core

/-!
# A7 Commutative Algebra, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of A7 Commutative Algebra. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A7.Ch07PrincipalIdealTheorem`.
-/

namespace Math3.Exercises.A7

/-- **Exercise (the principal ideal theorem in Lean).** In Mathlib the height of an ideal is
`Ideal.height`, and the minimal primes over `I` are `I.minimalPrimes`. Prove the principal ideal
theorem. -/
@[book "exr:kpit-lean"]
def KpitLean : Prop :=
  ∀ (R : Type*) [CommRing R] [IsNoetherianRing R] (x : R) (p : Ideal R),
    p ∈ (Ideal.span {x}).minimalPrimes → p.height ≤ 1

/-- Replace `sorry` by your proof. -/
theorem kpitLean : KpitLean := by
  sorry

end Math3.Exercises.A7
