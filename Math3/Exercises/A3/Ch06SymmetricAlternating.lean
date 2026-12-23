/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.Perm.Fin
import Math3.A3.Ch06SymmetricAlternating

/-!
# A3 Groups, Chapter 6: exercises

The Lean form of some exercises of Chapter 6 of A3 Groups. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.A3.Ch06SymmetricAlternating`.
-/

namespace Math3.Exercises.A3

open Equiv Equiv.Perm Math3.A3

/-- **Exercise (sign and cycle type).** Show that a permutation of odd order is even.

Partial: This is task 2. Tasks 1 and 3 are not proved in Lean. -/
@[book "exr:alt-sign-cycle-type"]
def AltOddOrderEven : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (σ : Perm α), Odd (orderOf σ) → sign σ = 1

/-- Replace `sorry` by your proof. -/
theorem altOddOrderEven : AltOddOrderEven := by
  sorry

/-- **Exercise (two generators).** Show that the transposition `(1 2)` and the `n`-cycle
`c = (1 2 ... n)` generate `S_n`. Here the points are `0, ..., n + 1` and `c` is `finRotate`.

Partial: This is the conclusion of task 1. The formula for `c^k (1 2) c^(-k)` and task 2 are not
proved in Lean. -/
@[book "exr:alt-two-generators"]
def AltTwoGenerators : Prop :=
  ∀ n : ℕ, Subgroup.closure ({finRotate (n + 2), swap 0 1} : Set (Perm (Fin (n + 2)))) = ⊤

/-- Replace `sorry` by your proof. -/
theorem altTwoGenerators : AltTwoGenerators := by
  sorry

/-- **Exercise (inverse and conjugate).** Show that every `σ ∈ S_n` is conjugate to `σ⁻¹` in `S_n`.

Partial: This is task 1. Tasks 2 and 3 are not proved in Lean. -/
@[book "exr:alt-inverse-conjugate"]
def AltInverseConjugate : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (σ : Perm α), IsConj σ σ⁻¹

/-- Replace `sorry` by your proof. -/
theorem altInverseConjugate : AltInverseConjugate := by
  sorry

/-- **Exercise (commutator subgroups).** For `n ≥ 5`, show that `S_n' = A_n` and `A_n' = A_n`.

Partial: Task 2 is stated and proved. Task 1 is given only for `n ≥ 5`, and task 3 is not proved in
Lean. -/
@[book "exr:alt-commutator-sn"]
def AltCommutatorSn : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α], 5 ≤ Nat.card α →
    commutator (Perm α) = altGroup α ∧ ⁅altGroup α, altGroup α⁆ = altGroup α

/-- Replace `sorry` by your proof. -/
theorem altCommutatorSn : AltCommutatorSn := by
  sorry

end Math3.Exercises.A3
