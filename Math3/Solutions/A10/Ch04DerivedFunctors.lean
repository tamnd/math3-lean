/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A10.Ch04DerivedFunctors

/-!
# A10 Homological Algebra, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of A10 Homological Algebra, stated in
`Math3.Exercises.A10.Ch04DerivedFunctors`. The proof here is complete.
-/

universe u v

open CategoryTheory

namespace Math3.Solutions.A10

open Math3.Exercises.A10

/-- Solution of the exercise `exr:drvf-lean-zero`.
Mathlib has this isomorphism as `Functor.rightDerivedZeroIsoSelf`. -/
@[book "exr:drvf-lean-zero"]
theorem drvfLeanZero : DrvfLeanZero.{u, v} := by
  delta DrvfLeanZero
  intro C D _ _ _ _ _ F _ _
  exact ⟨F.rightDerivedZeroIsoSelf⟩

end Math3.Solutions.A10
