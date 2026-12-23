/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Math3.Core

/-!
# G13 Schemes, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of G13 Schemes. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G13.Ch01Sheaves`.
-/

namespace Math3.Exercises.G13

/-- **Exercise (homomorphisms from a field in Lean).** Show that each ring homomorphism from a
field to a local ring is local. In Mathlib a local homomorphism has the class `IsLocalHom f`:
the preimage of each unit is a unit. -/
@[book "exr:lrs-lean-field"]
def LrsLeanField : Prop :=
  ∀ (K R : Type) [Field K] [CommRing R] [IsLocalRing R] (f : K →+* R), IsLocalHom f

/-- Replace `sorry` by your proof. -/
theorem lrsLeanField : LrsLeanField := by
  sorry

end Math3.Exercises.G13
