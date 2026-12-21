/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Math3.Core

/-!
# F6 Category Theory, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of F6 Category Theory. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F6.Ch11KanExtensions`.
-/

namespace Math3.Exercises.F6

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory

/-- **Exercise (the Kan adjunction in Lean).** In Mathlib, `L.lan` is the left Kan extension
along `L` as a functor, and `(Functor.whiskeringLeft C D H).obj L` is the restriction along
`L`. Prove that the left Kan extension is a left adjoint of the restriction. An adjunction is
data, so the statement wraps it in `Nonempty`. -/
@[book "exr:kan-lean"]
def KanLean : Prop :=
  ∀ (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] (H : Type u₃)
    [Category.{v₃} H] (L : C ⥤ D) [∀ F : C ⥤ H, L.HasLeftKanExtension F],
    Nonempty (L.lan ⊣ (Functor.whiskeringLeft C D H).obj L)

/-- Replace `sorry` by your proof. -/
theorem kanLean : KanLean := by
  sorry

end Math3.Exercises.F6
