/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Iso
import Math3.Core

/-!
# F6 Category Theory, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of F6 Category Theory. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F6.Ch01Categories`.
-/

namespace Math3.Exercises.F6

universe v u

open CategoryTheory

/-- **Exercise (isomorphisms are monomorphisms in Lean).** In Mathlib the composite of
`g : Z ⟶ X` and `f : X ⟶ Y` is `g ≫ f`, and an isomorphism `f` has the inverse `inv f`. Prove that
an isomorphism can be cancelled on the right: `g ≫ f = h ≫ f` implies `g = h`. -/
@[book "exr:cat-lean-iso-mono"]
def CatLeanIsoMono : Prop :=
  ∀ (C : Type u) [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) [IsIso f] (g h : Z ⟶ X),
    g ≫ f = h ≫ f → g = h

/-- Replace `sorry` by your proof. -/
theorem catLeanIsoMono : CatLeanIsoMono := by
  sorry

end Math3.Exercises.F6
