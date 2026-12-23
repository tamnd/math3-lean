/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of A10 Homological Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.A10.Ch02LongExactSequences`.
-/

universe u v

open CategoryTheory

namespace Math3.Exercises.A10

/-- **Exercise (an acyclic cone in Lean).** Mathlib has the cone as `CochainComplex.mappingCone`,
and its cone triangle is distinguished in the homotopy category. Prove that a morphism with an
acyclic cone is a quasi-isomorphism. -/
@[book "exr:lexh-lean-cone"]
def LexhLeanCone : Prop :=
  ∀ (V : Type u) [Category.{v} V] [Abelian V] (A B : CochainComplex V ℤ) (f : A ⟶ B),
    (CochainComplex.mappingCone f).Acyclic → QuasiIso f

/-- Replace `sorry` by your proof. -/
theorem lexhLeanCone : LexhLeanCone.{u, v} := by
  sorry

end Math3.Exercises.A10
