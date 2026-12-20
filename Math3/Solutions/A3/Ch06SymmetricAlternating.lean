/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.Perm.Closure
import Math3.Exercises.A3.Ch06SymmetricAlternating

/-!
# A3 Groups, Chapter 6: solutions

The solutions of the Lean exercises of Chapter 6 of A3 Groups, stated in
`Math3.Exercises.A3.Ch06SymmetricAlternating`. Each proof here is complete.
-/

namespace Math3.Solutions.A3

open Equiv Equiv.Perm Math3.A3 Math3.Exercises.A3

/-- Solution of the exercise `exr:alt-sign-cycle-type`. The sign is a homomorphism, so
`sgn(σ)^m = sgn(σ^m) = 1` for the order `m` of `σ`. If `sgn σ = -1`, then `(-1)^m = -1` for odd
`m`, a contradiction. -/
@[book "exr:alt-sign-cycle-type"]
theorem altOddOrderEven : AltOddOrderEven := by
  intro α _ _ σ h
  have h1 : sign σ ^ orderOf σ = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  rcases Int.units_eq_one_or (sign σ) with h2 | h2
  · exact h2
  · rw [h2, h.neg_one_pow] at h1
    exact absurd h1 (by decide)

/-- Solution of the exercise `exr:alt-two-generators`. The rotation `c` is a cycle whose
support is all the points, and `c 0 = 1`, so `c` and `(0 c(0))` generate the whole group. -/
@[book "exr:alt-two-generators"]
theorem altTwoGenerators : AltTwoGenerators := by
  intro n
  have h := closure_cycle_adjacent_swap (isCycle_finRotate (n := n)) support_finRotate 0
  have h0 : finRotate (n + 2) 0 = 1 := finRotate_apply_zero
  rwa [h0] at h

/-- Solution of the exercise `exr:alt-inverse-conjugate`. The cycles of `σ⁻¹` are the cycles of
`σ` run the other way, so `σ` and `σ⁻¹` have the same cycle type. -/
@[book "exr:alt-inverse-conjugate"]
theorem altInverseConjugate : AltInverseConjugate := by
  intro α _ _ σ
  exact isConj_iff_cycleType_eq.mpr (cycleType_inv σ).symm

/-- Solution of the exercise `exr:alt-commutator-sn`. Both facts are in Mathlib. -/
@[book "exr:alt-commutator-sn"]
theorem altCommutatorSn : AltCommutatorSn := by
  intro α _ _ h5
  exact ⟨alternatingGroup.commutator_perm_eq h5, commutator_alternatingGroup_eq_self h5⟩

end Math3.Solutions.A3
