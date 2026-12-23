/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G13.Ch07Proj

/-!
# G13 Schemes, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of G13 Schemes, stated in
`Math3.Exercises.G13.Ch07Proj`. The proof here is complete.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace Math3.Solutions.G13

open Math3.Exercises.G13

/-- Solution of the exercise `exr:prj-lean`.
Properness is kept under composition, and a closed immersion is proper. The second
part uses the instance of Mathlib that `Proj.toSpecZero 𝒜` is proper for a graded algebra of
finite type. -/
@[book "exr:prj-lean"]
theorem prjLean : PrjLean.{u} := by
  delta PrjLean
  have h : ∀ {X P S : Scheme.{u}} (i : X ⟶ P) (π : P ⟶ S) [IsClosedImmersion i] [IsProper π],
      IsProper (i ≫ π) := by
    intro X P S i π _ _
    exact MorphismProperty.comp_mem _ i π inferInstance inferInstance
  refine ⟨h, ?_⟩
  intro σ A _ _ _ 𝒜 _ _ X i _
  exact h i (Proj.toSpecZero 𝒜)

end Math3.Solutions.G13
