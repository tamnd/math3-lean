/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Math3.Core

/-!
# G13 Schemes, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of G13 Schemes. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G13.Ch02Spec`.
-/

namespace Math3.Exercises.G13

/-- **Exercise (basic open sets of a product in Lean).** Prove $D(fg) = D(f) \cap D(g)$ in
Lean. In Mathlib the points of `PrimeSpectrum R` are the primes `x.asIdeal`, and `⊓` is the
intersection of open sets. Do not use `PrimeSpectrum.basicOpen_mul`. -/
@[book "exr:aff-lean"]
def AffLean : Prop :=
  ∀ (R : Type) [CommRing R] (f g : R),
    PrimeSpectrum.basicOpen (f * g) = PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen g

/-- Replace `sorry` by your proof. -/
theorem affLean : AffLean := by
  sorry

end Math3.Exercises.G13
