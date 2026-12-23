/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A5.Ch09Quintic

/-!
# A5 Galois Theory, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of A5 Galois Theory, stated in
`Math3.Exercises.A5.Ch09Quintic`. The proof here is complete.
-/

namespace Math3.Solutions.A5

open Math3.Exercises.A5

/-- Solution of the exercise `exr:quin-lean-s5`.
Mathlib has the claim for a type with at least 5 elements, counted as a cardinal, as
`Equiv.Perm.not_isSolvable`. The cardinal of `Fin n` is $n$. -/
@[book "exr:quin-lean-s5"]
theorem quinLeanS5 : QuinLeanS5 := by
  delta QuinLeanS5
  intro n hn
  refine Equiv.Perm.not_isSolvable (Fin n) ?_
  rw [Cardinal.mk_fin]
  exact_mod_cast hn

end Math3.Solutions.A5
