/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Adjunction.Basic
import Math3.Core

/-!
# F6 Category Theory, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of F6 Category Theory. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F6.Ch06Adjunctions`.
-/

namespace Math3.Exercises.F6

universe v₁ v₂ u₁ u₂

open CategoryTheory

/-- **Exercise (the triangle identity in Lean).** In Mathlib an adjunction `adj : F ⊣ G` has the
fields `unit` and `counit`, and its bijection of hom-sets is `adj.homEquiv X Y`. Prove the second
triangle identity, and prove that the transpose of the counit `ε_Y` is the identity of
`G(Y)`. -/
@[book "exr:adj-lean-triangle"]
def AdjLeanTriangle : Prop :=
  ∀ (C : Type u₁) (D : Type u₂) [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) (G : D ⥤ C)
    (adj : F ⊣ G) (Y : D),
    adj.unit.app (G.obj Y) ≫ G.map (adj.counit.app Y) = 𝟙 (G.obj Y) ∧
      adj.homEquiv (G.obj Y) Y (adj.counit.app Y) = 𝟙 (G.obj Y)

/-- Replace `sorry` by your proof. -/
theorem adjLeanTriangle : AdjLeanTriangle := by
  sorry

end Math3.Exercises.F6
