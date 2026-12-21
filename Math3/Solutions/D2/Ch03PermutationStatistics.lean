/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D2.Ch03PermutationStatistics

/-!
# D2 Combinatorics, Chapter 3: solutions

The solutions of the Lean exercises of Chapter 3 of D2 Combinatorics, stated in
`Math3.Exercises.D2.Ch03PermutationStatistics`. The proofs here are complete.
-/

namespace Math3.Solutions.D2

open Math3.Exercises.D2
open Finset Equiv

/-- Solution of the exercise `exr:pst-sign-sum`. Multiplication on the left by the transposition of
`0` and `1` is a bijection that changes the sign. -/
@[book "exr:pst-sign-sum"]
theorem pstSignSum : PstSignSum :=
  fun n hn => by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      rw [Ne, Fin.mk.injEq]
      omega
    refine Finset.card_nbij' (fun w => swap ⟨0, by omega⟩ ⟨1, by omega⟩ * w)
      (fun w => swap ⟨0, by omega⟩ ⟨1, by omega⟩ * w) ?_ ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_coe, Finset.mem_filter] at hw ⊢
      simp [Perm.sign_mul, Perm.sign_swap h01, hw.2]
    · intro w hw
      rw [Finset.mem_coe, Finset.mem_filter] at hw ⊢
      simp [Perm.sign_mul, Perm.sign_swap h01, hw.2]
    · intro w _
      exact swap_mul_self_mul _ _ _
    · intro w _
      exact swap_mul_self_mul _ _ _

/-- Solution of the exercise `exr:pst-inverse-inversions`. The map `(i, j) ↦ (w⁻¹ j, w⁻¹ i)` sends
the inversions of `w⁻¹` to the inversions of `w`, and `(i, j) ↦ (w j, w i)` is its inverse. -/
@[book "exr:pst-inverse-inversions"]
theorem pstInverseInversions : PstInverseInversions :=
  fun n w => by
    unfold Math3.D2.invBook
    refine Finset.card_nbij' (fun p => (w⁻¹ p.2, w⁻¹ p.1)) (fun p => (w p.2, w p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, hp.2.2, ?_⟩
      simpa only [Perm.inv_def, Equiv.apply_symm_apply] using hp.2.1
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, hp.2.2, ?_⟩
      simpa only [Perm.inv_def, Equiv.symm_apply_apply] using hp.2.1
    · intro p _
      simp only [Perm.inv_def, Equiv.apply_symm_apply]
    · intro p _
      simp only [Perm.inv_def, Equiv.symm_apply_apply]

end Math3.Solutions.D2
