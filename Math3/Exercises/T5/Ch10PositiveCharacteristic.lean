/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Math3.Core

/-!
# T5 Local Fields, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of T5 Local Fields. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.T5.Ch10PositiveCharacteristic`.
-/

open MvPolynomial

namespace Math3.Exercises.T5

/-- **Exercise (forms over a finite field in Lean).** Prove in Lean that a form of degree
$d \geq 1$ in more than $d$ variables over a finite field has a nontrivial zero. Mathlib has the
theorem of Chevalley and Warning as `char_dvd_card_solutions`. -/
@[book "exr:lpos-lean"]
def LposLean : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (d n : ℕ), 1 ≤ d → d < n →
    ∀ f : MvPolynomial (Fin n) K, f.IsHomogeneous d → ∃ x : Fin n → K, x ≠ 0 ∧ eval x f = 0

/-- Replace `sorry` by your proof. -/
theorem lposLean : LposLean := by
  sorry

end Math3.Exercises.T5
