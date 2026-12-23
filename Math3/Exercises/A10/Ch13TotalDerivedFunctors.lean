/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 13: exercises

The Lean form of the Lean exercise of Chapter 13 of A10 Homological Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.A10.Ch13TotalDerivedFunctors`.
-/

universe u v

open CategoryTheory

namespace Math3.Exercises.A10

/-- **Exercise (two total derived functors in Lean).** State and prove in Lean with Mathlib that
two total derived functors of $F$ on the right are isomorphic. Use the class
`Functor.IsRightDerivedFunctor`. -/
@[book "exr:tdrf-lean"]
def TdrfLean : Prop :=
  ∀ (C D H : Type u) [Category.{v} C] [Category.{v} D] [Category.{v} H] (F : C ⥤ H)
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] (RF RF' : D ⥤ H)
    (α : F ⟶ L ⋙ RF) (β : F ⟶ L ⋙ RF') [RF.IsRightDerivedFunctor α W]
    [RF'.IsRightDerivedFunctor β W], Nonempty (RF ≅ RF')

/-- Replace `sorry` by your proof. -/
theorem tdrfLean : TdrfLean.{u, v} := by
  sorry

end Math3.Exercises.A10
