/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Math3.Core

/-!
# F6 Category Theory, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of F6 Category Theory. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F6.Ch07AdjointFunctorTheorems`.
-/

namespace Math3.Exercises.F6

universe v u u'

open CategoryTheory Limits

/-- **Exercise (the general adjoint functor theorem in Lean).** In Mathlib,
`SolutionSetCondition.{v} G` is the solution set condition for `G : D ⥤ C`, with the index set
in the universe `v` of the morphisms, and `G.IsRightAdjoint` says that `G` has a left adjoint.
Prove that a functor from a complete category that preserves limits and has the solution set
condition is a right adjoint, and that each right adjoint has the solution set condition. -/
@[book "exr:aft-lean"]
def AftLean : Prop :=
  (∀ (C : Type u) [Category.{v} C] (D : Type u') [Category.{v} D] [HasLimits D] (G : D ⥤ C)
      [PreservesLimits G], SolutionSetCondition.{v} G → G.IsRightAdjoint) ∧
    ∀ (C : Type u) [Category.{v} C] (D : Type u') [Category.{v} D] (G : D ⥤ C)
      [G.IsRightAdjoint], SolutionSetCondition.{v} G

/-- Replace `sorry` by your proof. -/
theorem aftLean : AftLean := by
  sorry

end Math3.Exercises.F6
