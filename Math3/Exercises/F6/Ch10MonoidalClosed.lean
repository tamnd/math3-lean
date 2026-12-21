/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Math3.Core

/-!
# F6 Category Theory, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of F6 Category Theory. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F6.Ch10MonoidalClosed`.
-/

namespace Math3.Exercises.F6

universe v u

open CategoryTheory MonoidalCategory

/-- **Exercise (the closed bijection in Lean).** In Mathlib a monoidal closed category has the
internal hom `ihom A`, a right adjoint of `tensorLeft A`, the functor `A ⊗ -`, and
`ihom.adjunction A` is the adjunction. Prove that the morphisms `A ⊗ X ⟶ Y` are in bijection
with the morphisms `X ⟶ (ihom A).obj Y`. The bijection is data, so the statement wraps it in
`Nonempty`. -/
@[book "exr:mcc-lean"]
def MccLean : Prop :=
  ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C] (A X Y : C),
    Nonempty ((A ⊗ X ⟶ Y) ≃ (X ⟶ (ihom A).obj Y))

/-- Replace `sorry` by your proof. -/
theorem mccLean : MccLean := by
  sorry

end Math3.Exercises.F6
