/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.T5.Ch09WittVectors

/-!
# T5 Local Fields, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of T5 Local Fields, stated in
`Math3.Exercises.T5.Ch09WittVectors`. The proof here is complete.
-/

namespace Math3.Solutions.T5

open Math3.Exercises.T5

/-- Solution of the exercise `exr:lwit-lean`.
On `WittVector p (ZMod p)` the Frobenius is the identity, so
`verschiebung x = verschiebung (frobenius x) = x * p`. -/
@[book "exr:lwit-lean"]
theorem lwitLean : LwitLean := by
  delta LwitLean
  intro p _
  refine ⟨WittVector.equiv p, fun x => ?_⟩
  have hV : WittVector.verschiebung x = x * (p : WittVector p (ZMod p)) := by
    conv_lhs => rw [← WittVector.frobenius_zmodp p x]
    exact WittVector.verschiebung_frobenius x
  rw [hV, map_mul, map_natCast, mul_comm]

end Math3.Solutions.T5
