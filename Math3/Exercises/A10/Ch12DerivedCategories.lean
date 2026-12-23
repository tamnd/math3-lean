/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of A10 Homological Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.A10.Ch12DerivedCategories`.
-/

universe u v w

open CategoryTheory

namespace Math3.Exercises.A10

/-- **Exercise (quasi-isomorphisms in the derived category in Lean).** Mathlib has the derived
category of an abelian category `C` as `DerivedCategory C`, with the functor `DerivedCategory.Q`
from complexes. Prove that it sends a quasi-isomorphism to an isomorphism. -/
@[book "exr:dcat-lean-localization"]
def DcatLeanLocalization : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (K L : CochainComplex C ℤ) (f : K ⟶ L) [QuasiIso f], IsIso (DerivedCategory.Q.map f)

/-- Replace `sorry` by your proof. -/
theorem dcatLeanLocalization : DcatLeanLocalization.{u, v, w} := by
  sorry

end Math3.Exercises.A10
