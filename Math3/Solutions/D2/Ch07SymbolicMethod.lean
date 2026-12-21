/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D2.Ch07SymbolicMethod

/-!
# D2 Combinatorics, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of D2 Combinatorics, stated in
`Math3.Exercises.D2.Ch07SymbolicMethod`. The proof here is complete.
-/

namespace Math3.Solutions.D2

open Math3.Exercises.D2
open Finset

/-- Solution of the exercise `exr:smb-parts-one-two`. Mathlib's `Nat.fib_succ_eq_sum_choose` gives
the sum over the antidiagonal. Swap the two entries, and write the antidiagonal as a range. -/
@[book "exr:smb-parts-one-two"]
theorem smbPartsOneTwo : SmbPartsOneTwo :=
  fun n => by
    rw [Nat.fib_succ_eq_sum_choose, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rfl

end Math3.Solutions.D2
