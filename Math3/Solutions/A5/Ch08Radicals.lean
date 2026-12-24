/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A5.Ch08Radicals

/-!
# A5 Galois Theory, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of A5 Galois Theory, stated in
`Math3.Exercises.A5.Ch08Radicals`. The proof here is complete.
-/

open Polynomial

namespace Math3.Solutions.A5

open Math3.Exercises.A5

/-- Solution of the exercise `exr:kumm-lean-x5-minus-2`.
Mathlib proves that the Galois group of $x^n - a$ is solvable over any field, in the lemma
`gal_X_pow_sub_C_isSolvable`. -/
@[book "exr:kumm-lean-x5-minus-2"]
theorem kummLeanX5Minus2 : KummLeanX5Minus2 := by
  delta KummLeanX5Minus2
  exact gal_X_pow_sub_C_isSolvable 5 2

end Math3.Solutions.A5
