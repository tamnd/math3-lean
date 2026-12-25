/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.LocalRing.Module
import Math3.Core

/-!
# A7 Commutative Algebra, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of A7 Commutative Algebra. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A7.Ch12Flatness`.
-/

namespace Math3.Exercises.A7

/-- **Exercise (a flat module over a local ring, in Lean).** In Mathlib a flat module is
`Module.Flat`. Prove that a finitely presented flat module over a local ring is free. -/
@[book "exr:flt-lean"]
def FltLean : Prop :=
  ∀ (A M : Type*) [CommRing A] [IsLocalRing A] [AddCommGroup M] [Module A M]
    [Module.FinitePresentation A M] [Module.Flat A M], Module.Free A M

/-- Replace `sorry` by your proof. -/
theorem fltLean : FltLean := by
  sorry

end Math3.Exercises.A7
