/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Preadditive.Basic
import Math3.Core

/-!
# F6 Category Theory, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of F6 Category Theory. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F6.Ch09AbelianCategories`.
-/

namespace Math3.Exercises.F6

universe v u

open CategoryTheory

/-- **Exercise (monomorphisms in a preadditive category in Lean).** In Mathlib, a preadditive
category is the class `Preadditive`, and `Preadditive.sub_comp` says
`(g - h) ≫ f = g ≫ f - h ≫ f`. Prove that if each `g` with `g ≫ f = 0` is `0`, then `f` is a
monomorphism. -/
@[book "exr:abc-lean"]
def AbcLean : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Preadditive C] {X Y : C} (f : X ⟶ Y),
    (∀ {Z : C} (g : Z ⟶ X), g ≫ f = 0 → g = 0) → Mono f

/-- Replace `sorry` by your proof. -/
theorem abcLean : AbcLean := by
  sorry

end Math3.Exercises.F6
