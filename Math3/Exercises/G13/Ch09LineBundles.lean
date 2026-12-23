/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Math3.Core

/-!
# G13 Schemes, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of G13 Schemes. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G13.Ch09LineBundles`.
-/

namespace Math3.Exercises.G13

/-- **Exercise (the order of a product).** State and prove in Lean that $v(ab) = v(a) + v(b)$
for the order $v$ of a discrete valuation ring, with the value $\infty$ at $0$. In Mathlib the
order is `IsDiscreteValuationRing.addVal R`, with values in `ℕ∞`. -/
@[book "exr:lbd-lean"]
def LbdLean : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (a b : R),
    IsDiscreteValuationRing.addVal R (a * b) =
      IsDiscreteValuationRing.addVal R a + IsDiscreteValuationRing.addVal R b

/-- Replace `sorry` by your proof. -/
theorem lbdLean : LbdLean := by
  sorry

end Math3.Exercises.G13
