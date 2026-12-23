/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G13.Ch03Schemes

/-!
# G13 Schemes, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of G13 Schemes, stated in
`Math3.Exercises.G13.Ch03Schemes`. The proof here is complete.
-/

universe u

open AlgebraicGeometry

namespace Math3.Solutions.G13

open Math3.Exercises.G13

/-- Solution of the exercise `exr:schm-lean`.
An affine open set `U` says that the scheme `U` is affine. For `U = ⊤` this scheme
is isomorphic to `X` by `Scheme.topIso`, and a scheme that is isomorphic to an affine scheme is
affine. -/
@[book "exr:schm-lean"]
theorem schmLean : SchmLean.{u} := by
  delta SchmLean
  intro X U hU h
  subst h
  have : IsAffine (⊤ : X.Opens) := hU
  exact .of_isIso X.topIso.inv

end Math3.Solutions.G13
