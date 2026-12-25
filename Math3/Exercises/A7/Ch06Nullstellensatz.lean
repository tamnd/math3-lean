/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Nullstellensatz
import Math3.Core

/-!
# A7 Commutative Algebra, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of A7 Commutative Algebra. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A7.Ch06Nullstellensatz`.
-/

namespace Math3.Exercises.A7

open MvPolynomial

/-- **Exercise (the strong Nullstellensatz in Lean).** In Mathlib the zero set of an ideal of
polynomials is `MvPolynomial.zeroLocus`. Prove the strong Nullstellensatz in the form with a power
of `f`, from `MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`. -/
@[book "exr:nlst-lean"]
def NlstLean : Prop :=
  ∀ {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ} (J : Ideal (MvPolynomial (Fin n) k))
    (f : MvPolynomial (Fin n) k), (∀ a ∈ zeroLocus k J, aeval a f = 0) → ∃ m : ℕ, f ^ m ∈ J

/-- Replace `sorry` by your proof. -/
theorem nlstLean : NlstLean := by
  sorry

end Math3.Exercises.A7
