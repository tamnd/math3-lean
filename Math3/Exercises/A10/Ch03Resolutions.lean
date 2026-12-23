/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of A10 Homological Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.A10.Ch03Resolutions`.
-/

universe u v

open CategoryTheory

namespace Math3.Exercises.A10

/-- **Exercise (projective resolutions in Lean).** Show in Lean that two projective resolutions
of an object of an abelian category are homotopy equivalent. -/
@[book "exr:resl-lean"]
def ReslLean : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Abelian C] (X : C) (P Q : ProjectiveResolution X),
    Nonempty (HomotopyEquiv P.complex Q.complex)

/-- Replace `sorry` by your proof. -/
theorem reslLean : ReslLean.{u, v} := by
  sorry

end Math3.Exercises.A10
