/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso
import Math3.Core

/-!
# F6 Category Theory, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of F6 Category Theory. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F6.Ch02Functors`.
-/

namespace Math3.Exercises.F6

universe v v' u u'

open CategoryTheory

/-- **Exercise (functors keep isomorphisms in Lean).** In Mathlib a functor `F : C ⥤ D` acts on
morphisms by `F.map`. Prove that `F.map (inv f)` is a two-sided inverse of `F.map f` for each
isomorphism `f`. -/
@[book "exr:fnt-lean-iso"]
def FntLeanIso : Prop :=
  ∀ (C : Type u) (D : Type u') [Category.{v} C] [Category.{v'} D] (F : C ⥤ D) {X Y : C}
    (f : X ⟶ Y) [IsIso f],
    F.map f ≫ F.map (inv f) = 𝟙 (F.obj X) ∧ F.map (inv f) ≫ F.map f = 𝟙 (F.obj Y)

/-- Replace `sorry` by your proof. -/
theorem fntLeanIso : FntLeanIso := by
  sorry

end Math3.Exercises.F6
