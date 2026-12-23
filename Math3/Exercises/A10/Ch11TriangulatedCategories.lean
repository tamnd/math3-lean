/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of A10 Homological Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.A10.Ch11TriangulatedCategories`.
-/

universe u v

open CategoryTheory Limits Pretriangulated

namespace Math3.Exercises.A10

/-- **Exercise (the first two morphisms in Lean).** Prove in Lean with Mathlib that the
composite of the first two morphisms of a distinguished triangle is $0$. State the claim for
`Pretriangulated.distinguishedTriangles`. -/
@[book "exr:tria-lean"]
def TriaLean : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (T : Triangle C),
    T ∈ (distinguishedTriangles : Set (Triangle C)) → T.mor₁ ≫ T.mor₂ = 0

/-- Replace `sorry` by your proof. -/
theorem triaLean : TriaLean.{u, v} := by
  sorry

end Math3.Exercises.A10
