/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Ideal.Cotangent
import Math3.Core

/-!
# A7 Commutative Algebra, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of A7 Commutative Algebra. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A7.Ch11RegularLocalRings`.
-/

namespace Math3.Exercises.A7

open IsLocalRing

/-- **Exercise (a cotangent space that is zero, in Lean).** Mathlib writes the cotangent space of a
local ring as `CotangentSpace`. Prove that it is zero exactly when the Noetherian local ring is a
field. -/
@[book "exr:rlr-lean"]
def RlrLean : Prop :=
  ∀ (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
    Module.finrank (ResidueField R) (CotangentSpace R) = 0 ↔ IsField R

/-- Replace `sorry` by your proof. -/
theorem rlrLean : RlrLean := by
  sorry

end Math3.Exercises.A7
