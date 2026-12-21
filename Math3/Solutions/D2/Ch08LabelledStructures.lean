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
  by decide

/-- Solution of the exercise `exr:lbl-no-fixed-maps`. Each `i` has `n - 1` choices of `f(i) ≠ i`,
and the choices are independent. -/
@[book "exr:lbl-no-fixed-maps"]
theorem lblNoFixedMaps : LblNoFixedMaps :=
  fun n => by
    rw [Fintype.card_congr (Equiv.subtypePiEquivPi), Fintype.card_pi]
    simp [Fintype.card_subtype_compl]

end Math3.Solutions.D2
