/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Math3.Exercises.F6.Ch03Equivalences

/-!
# F6 Category Theory, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of F6 Category Theory, stated in
`Math3.Exercises.F6.Ch03Equivalences`. The proof here is complete.
-/

namespace Math3.Solutions.F6

open CategoryTheory Math3.Exercises.F6

/-- Solution of the exercise `exr:eqv-lean-faithful`. The map of `F ⋙ G` on morphisms is
`G.map ∘ F.map`, and a composite of two injective maps is injective. Mathlib has this as
`Functor.Faithful.comp`. -/
@[book "exr:eqv-lean-faithful"]
theorem eqvLeanFaithful : EqvLeanFaithful := by
  intro C D E _ _ _ F G _ _
  exact ⟨fun h => F.map_injective (G.map_injective h)⟩

end Math3.Solutions.F6
