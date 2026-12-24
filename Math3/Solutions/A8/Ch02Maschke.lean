/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A8.Ch02Maschke

/-!
# A8 Representations of Finite Groups, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of A8 Representations of Finite Groups, stated in
`Math3.Exercises.A8.Ch02Maschke`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

/-- Solution of the exercise `exr:msk-lean`.
This is Mathlib's `MonoidAlgebra.Submodule.exists_isCompl`. -/
@[book "exr:msk-lean"]
theorem mskLean : MskLean.{u} := by
  delta MskLean
  intro k G V _ _ _ _ _ _ p
  exact MonoidAlgebra.Submodule.exists_isCompl p

end Math3.Solutions.A8
