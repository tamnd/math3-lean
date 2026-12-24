/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.Perm.Cycle.Type
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of A8 Representations of Finite Groups. Each
exercise is a `def` of type `Prop` that carries the label of the book, and next to it a stub with
`sorry` for you to fill in. The solution is in `Math3.Solutions.A8.Ch08SymmetricGroup`.
-/

namespace Math3.Exercises.A8

/-- **Exercise (permutations are conjugate to their inverses in Lean).** Mathlib writes the
cycle type of a permutation $\sigma$ as `σ.cycleType`, and `Equiv.Perm.isConj_iff_cycleType_eq`
says that two permutations are conjugate exactly when they have the same cycle type. Use it to
show that every permutation is conjugate to its inverse, so that the characters of $S_n$ are
real. -/
@[book "exr:symr-lean-inverse"]
def SymrLeanInverse : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), IsConj σ σ⁻¹

/-- Replace `sorry` by your proof. -/
theorem symrLeanInverse : SymrLeanInverse := by
  sorry

end Math3.Exercises.A8
