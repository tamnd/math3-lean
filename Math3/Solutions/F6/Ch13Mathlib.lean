/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Category.Preorder
import Math3.Exercises.F6.Ch13Mathlib

/-!
# F6 Category Theory, Chapter 13: solutions

The solution of the Lean exercise of Chapter 13 of F6 Category Theory, stated in
`Math3.Exercises.F6.Ch13Mathlib`. The proof here is complete.
-/

namespace Math3.Solutions.F6

open CategoryTheory Math3.Exercises.F6

/-- Solution of the exercise `exr:ctml-lean`. The proof of monotonicity takes `a ≤ b` to
`2 * a ≤ 2 * b` by `omega`, and the functor sends `3` to `6` by `rfl`. -/
@[book "exr:ctml-lean"]
theorem ctmlLean : CtmlLean :=
  ⟨fun a b h => show 2 * a ≤ 2 * b by omega, rfl⟩

end Math3.Solutions.F6
