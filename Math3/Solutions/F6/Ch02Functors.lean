/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso
import Math3.Exercises.F6.Ch02Functors

/-!
# F6 Category Theory, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of F6 Category Theory, stated in
`Math3.Exercises.F6.Ch02Functors`. The proof here is complete.
-/

namespace Math3.Solutions.F6

open CategoryTheory Math3.Exercises.F6

/-- Solution of the exercise `exr:fnt-lean-iso`. Each half is `F.map` of a composite, by
`Functor.map_comp`. The composites `f ≫ inv f` and `inv f ≫ f` are identities, and `F` sends
identities to identities by `Functor.map_id`. -/
@[book "exr:fnt-lean-iso"]
theorem fntLeanIso : FntLeanIso := by
  intro C D _ _ F X Y f _
  constructor
  · rw [← F.map_comp, IsIso.hom_inv_id, F.map_id]
  · rw [← F.map_comp, IsIso.inv_hom_id, F.map_id]

end Math3.Solutions.F6
