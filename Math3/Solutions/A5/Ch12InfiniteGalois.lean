/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A5.Ch12InfiniteGalois

/-!
# A5 Galois Theory, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of A5 Galois Theory, stated in
`Math3.Exercises.A5.Ch12InfiniteGalois`. The proof here is complete.
-/

universe u v

namespace Math3.Solutions.A5

open Math3.Exercises.A5

/-- Solution of the exercise `exr:igal-lean`.
Mathlib states $L^{\operatorname{Gal}(L/F)} = F$ for every Galois extension as
`InfiniteGalois.fixedField_fixingSubgroup`, so each field is the fixed field of its fixing
subgroup. -/
@[book "exr:igal-lean"]
theorem igalLean : IgalLean.{u, v} := by
  delta IgalLean
  intro k K _ _ _ _ L M h
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, h, InfiniteGalois.fixedField_fixingSubgroup M]

end Math3.Solutions.A5
