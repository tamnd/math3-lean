/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Kaehler.Polynomial
import Math3.Core

/-!
# G13 Schemes, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of G13 Schemes. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G13.Ch10Smooth`.
-/

namespace Math3.Exercises.G13

/-- **Exercise (differentials of a polynomial ring).** State and prove in Lean that the module
of differentials of a polynomial ring $R[x_i : i \in I]$ over $R$ is free. The name `Ω[S⁄R]` is
the notation of Mathlib for `KaehlerDifferential R S`. -/
@[book "exr:smo-lean"]
def SmoLean : Prop :=
  ∀ (R I : Type) [CommRing R], Module.Free (MvPolynomial I R) Ω[MvPolynomial I R⁄R]

/-- Replace `sorry` by your proof. -/
theorem smoLean : SmoLean := by
  sorry

end Math3.Exercises.G13
