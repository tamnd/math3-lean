/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Math3.Core

/-!
# F6 Category Theory, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of F6 Category Theory. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F6.Ch03Equivalences`.
-/

namespace Math3.Exercises.F6

universe v v' v'' u u' u''

open CategoryTheory

/-- **Exercise (composites of faithful functors in Lean).** In Mathlib a functor `F : C ⥤ D` is
faithful when it has an instance `F.Faithful`, and the composite of `F` and `G` is `F ⋙ G`. Prove
that the composite of two faithful functors is faithful. -/
@[book "exr:eqv-lean-faithful"]
def EqvLeanFaithful : Prop :=
  ∀ (C : Type u) (D : Type u') (E : Type u'') [Category.{v} C] [Category.{v'} D]
    [Category.{v''} E] (F : C ⥤ D) (G : D ⥤ E),
    F.Faithful → G.Faithful → (F ⋙ G).Faithful

/-- Replace `sorry` by your proof. -/
theorem eqvLeanFaithful : EqvLeanFaithful := by
  sorry

end Math3.Exercises.F6
