/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A7.Ch02Localization

/-!
# A7 Commutative Algebra, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of A7 Commutative Algebra, stated in
`Math3.Exercises.A7.Ch02Localization`. The proof here is complete.
-/

namespace Math3.Solutions.A7

open Math3.Exercises.A7

/-- Solution of the exercise `exr:lclz-lean`.
The instance that `infer_instance` finds is `Localization.AtPrime.isLocalRing`, which is
`prop:lclz-local` in Mathlib. -/
@[book "exr:lclz-lean"]
theorem lclzLean : LclzLean := by
  delta LclzLean
  intro R _ P _
  infer_instance

end Math3.Solutions.A7
