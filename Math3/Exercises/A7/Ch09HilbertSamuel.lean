/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Math3.Core

/-!
# A7 Commutative Algebra, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of A7 Commutative Algebra. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A7.Ch09HilbertSamuel`.
-/

namespace Math3.Exercises.A7

/-- **Exercise (the Hilbert polynomial of a series, in Lean).** The series `p(t) / (1 - t) ^ d` has
coefficients that agree with one polynomial for large `n`. Prove this in Lean with Mathlib, where
`invOneSubPow F d` stands for `1 / (1 - t) ^ d`. -/
@[book "exr:hsam-lean"]
def HsamLean : Prop :=
  ∀ (F : Type*) [Field F] [CharZero F] (p : Polynomial F) (d : ℕ),
    ∃! h : Polynomial F, ∃ N : ℕ, ∀ n > N,
      PowerSeries.coeff n (p * PowerSeries.invOneSubPow F d : PowerSeries F) = h.eval (n : F)

/-- Replace `sorry` by your proof. -/
theorem hsamLean : HsamLean := by
  sorry

end Math3.Exercises.A7
