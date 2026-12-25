/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.HopkinsLevitzki
import Math3.Core

/-!
# A7 Commutative Algebra, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of A7 Commutative Algebra. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A7.Ch03NoetherianArtinian`.
-/

namespace Math3.Exercises.A7

/-- **Exercise (Akizuki's theorem in Lean).** In Mathlib a ring of dimension `0` is one with
`Ring.KrullDimLE 0 R`. State `thm:nart-akizuki` and prove it from the library. -/
@[book "exr:nart-lean"]
def NartLean : Prop :=
  ∀ (R : Type*) [CommRing R], IsArtinianRing R ↔ IsNoetherianRing R ∧ Ring.KrullDimLE 0 R

/-- Replace `sorry` by your proof. -/
theorem nartLean : NartLean := by
  sorry

end Math3.Exercises.A7
