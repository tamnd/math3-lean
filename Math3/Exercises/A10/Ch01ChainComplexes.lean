/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of A10 Homological Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.A10.Ch01ChainComplexes`.
-/

universe u v

open CategoryTheory

namespace Math3.Exercises.A10

/-- **Exercise (homotopic morphisms in Lean).** Mathlib has the structure `Homotopy f g` for
morphisms of complexes. Prove that homotopic morphisms agree on homology. -/
@[book "exr:chcx-lean-homotopy"]
def ChcxLeanHomotopy : Prop :=
  ∀ (V : Type u) [Category.{v} V] [Abelian V] (A B : CochainComplex V ℤ) (f g : A ⟶ B),
    Homotopy f g → ∀ i : ℤ, HomologicalComplex.homologyMap f i = HomologicalComplex.homologyMap g i

/-- Replace `sorry` by your proof. -/
theorem chcxLeanHomotopy : ChcxLeanHomotopy.{u, v} := by
  sorry

end Math3.Exercises.A10
