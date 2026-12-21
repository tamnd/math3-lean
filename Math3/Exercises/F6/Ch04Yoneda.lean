/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Yoneda
import Math3.Core

/-!
# F6 Category Theory, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of F6 Category Theory. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F6.Ch04Yoneda`.
-/

namespace Math3.Exercises.F6

universe v u

open CategoryTheory

/-- **Exercise (isomorphic objects by Yoneda in Lean).** In Mathlib the Yoneda embedding is
`yoneda : C ⥤ Cᵒᵖ ⥤ Type v`, and `Yoneda.fullyFaithful` says that it is fully faithful. Prove
that an isomorphism `yoneda.obj X ≅ yoneda.obj Y` gives an isomorphism `X ≅ Y`. -/
@[book "exr:yon-lean-iso"]
def YonLeanIso : Prop :=
  ∀ (C : Type u) [Category.{v} C] (X Y : C), (yoneda.obj X ≅ yoneda.obj Y) → Nonempty (X ≅ Y)

/-- Replace `sorry` by your proof. -/
theorem yonLeanIso : YonLeanIso := by
  sorry

end Math3.Exercises.F6
