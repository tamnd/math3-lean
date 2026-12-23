/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G13.Ch05Morphisms

/-!
# G13 Schemes, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of G13 Schemes, stated in
`Math3.Exercises.G13.Ch05Morphisms`. The proof here is complete.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace Math3.Solutions.G13

open Math3.Exercises.G13

/-- Solution of the exercise `exr:mph-lean`.
Mathlib has the statement under the name
`IsFinite.iff_isIntegralHom_and_locallyOfFiniteType`. On affine open sets it is the fact that
an integral homomorphism of finite type is finite. -/
@[book "exr:mph-lean"]
theorem mphLean : MphLean.{u} := by
  delta MphLean
  intro X Y f
  exact IsFinite.iff_isIntegralHom_and_locallyOfFiniteType f

end Math3.Solutions.G13
