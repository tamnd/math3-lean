/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Abelian.RightDerived
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of A10 Homological Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.A10.Ch04DerivedFunctors`.
-/

universe u v

open CategoryTheory

namespace Math3.Exercises.A10

/-- **Exercise (the derived functor in degree $0$ in Lean).** Mathlib writes $R^iF$ as
`F.rightDerived i`. Show that $R^0F$ is $F$ for a left exact functor. -/
@[book "exr:drvf-lean-zero"]
def DrvfLeanZero : Prop :=
  ∀ (C D : Type u) [Category.{v} C] [Category.{v} D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [Limits.PreservesFiniteLimits F],
    Nonempty (F.rightDerived 0 ≅ F)

/-- Replace `sorry` by your proof. -/
theorem drvfLeanZero : DrvfLeanZero.{u, v} := by
  sorry

end Math3.Exercises.A10
