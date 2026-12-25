/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Ideal.IsPrimary
import Math3.Core

/-!
# A7 Commutative Algebra, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of A7 Commutative Algebra. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A7.Ch04PrimaryDecomposition`.
-/

namespace Math3.Exercises.A7

/-- **Exercise (the radical of a primary ideal, in Lean).** In Mathlib a primary ideal is
`Ideal.IsPrimary`. Prove that its radical is prime. -/
@[book "exr:pdec-lean"]
def PdecLean : Prop :=
  ∀ (R : Type*) [CommRing R] {I : Ideal R}, I.IsPrimary → I.radical.IsPrime

/-- Replace `sorry` by your proof. -/
theorem pdecLean : PdecLean := by
  sorry

end Math3.Exercises.A7
