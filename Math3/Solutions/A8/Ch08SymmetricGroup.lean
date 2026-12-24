/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A8.Ch08SymmetricGroup

/-!
# A8 Representations of Finite Groups, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of A8 Representations of Finite Groups, stated in
`Math3.Exercises.A8.Ch08SymmetricGroup`. The proof here is complete.
-/

namespace Math3.Solutions.A8

open Math3.Exercises.A8

/-- Solution of the exercise `exr:symr-lean-inverse`.
A permutation and its inverse have the same cycle type, by `Equiv.Perm.cycleType_inv`. -/
@[book "exr:symr-lean-inverse"]
theorem symrLeanInverse : SymrLeanInverse := by
  delta SymrLeanInverse
  intro n σ
  exact Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv σ).symm

end Math3.Solutions.A8
