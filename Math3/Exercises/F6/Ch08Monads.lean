/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Monad.Adjunction
import Math3.Core

/-!
# F6 Category Theory, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of F6 Category Theory. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F6.Ch08Monads`.
-/

namespace Math3.Exercises.F6

universe v₁ v₂ u₁ u₂

open CategoryTheory

/-- **Exercise (the monad of an adjunction in Lean).** In Mathlib, `adj.toMonad` is the monad
of an adjunction `adj : F ⊣ G`, with the unit `η` and the multiplication `μ`. Show that its
functor sends `X` to `G(F(X))` and that its multiplication at `X` is `G(ε_{F(X)})`. -/
@[book "exr:mnd-lean"]
def MndLean : Prop :=
  ∀ (C : Type u₁) (D : Type u₂) [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) (G : D ⥤ C)
    (adj : F ⊣ G) (X : C),
    adj.toMonad.obj X = G.obj (F.obj X) ∧ adj.toMonad.μ.app X = G.map (adj.counit.app (F.obj X))

/-- Replace `sorry` by your proof. -/
theorem mndLean : MndLean := by
  sorry

end Math3.Exercises.F6
