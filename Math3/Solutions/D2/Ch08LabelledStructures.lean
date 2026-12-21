/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D2.Ch08LabelledStructures

/-!
# D2 Combinatorics, Chapter 8: solutions

The solutions of the Lean exercises of Chapter 8 of D2 Combinatorics, stated in
`Math3.Exercises.D2.Ch08LabelledStructures`. The proofs here are complete.
-/

namespace Math3.Solutions.D2

open Math3.Exercises.D2
open Finset
open scoped Nat

/-- Solution of the exercise `exr:lbl-involutions-small`. Both claims are finite computations with
natural numbers. -/
@[book "exr:lbl-involutions-small"]
theorem lblInvolutionsSmall : LblInvolutionsSmall :=
  by
    delta LblInvolutionsSmall
    decide +kernel

/-- Solution of the exercise `exr:lbl-no-fixed-maps`. Each `i` has `n - 1` choices of `f(i) ≠ i`,
and the choices are independent. -/
@[book "exr:lbl-no-fixed-maps"]
theorem lblNoFixedMaps : LblNoFixedMaps :=
  fun n => by
    have e : {f : Fin n → Fin n // ∀ i, f i ≠ i} ≃ ∀ i : Fin n, {j : Fin n // j ≠ i} :=
      Equiv.subtypePiEquivPi (p := fun i j => j ≠ i)
    rw [Fintype.card_congr e, Fintype.card_pi]
    have h : ∀ i : Fin n, Fintype.card {j : Fin n // j ≠ i} = n - 1 := fun i => by
      rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Math3.Solutions.D2
