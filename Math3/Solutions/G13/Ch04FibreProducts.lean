/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G13.Ch04FibreProducts

/-!
# G13 Schemes, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of G13 Schemes, stated in
`Math3.Exercises.G13.Ch04FibreProducts`. The proof here is complete.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace Math3.Solutions.G13

open Math3.Exercises.G13

/-- Solution of the exercise `exr:fpr-lean`.
The functor `Spec` turns the pushout `CommRingCat.isPushout_tensorProduct` of rings
into a pullback of schemes. -/
@[book "exr:fpr-lean"]
theorem fprLean : FprLean.{u} := by
  delta FprLean
  intro R A B _ _ _ _ _
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R A B)

end Math3.Solutions.G13
