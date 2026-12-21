/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Math3.Core

/-!
# F6 Category Theory, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of F6 Category Theory. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.F6.Ch05Limits`.
-/

namespace Math3.Exercises.F6

universe v u

open CategoryTheory Limits

/-- **Exercise (terminal objects in Lean).** In Mathlib `IsTerminal T` says that `T` is a
terminal object, `hT.from X : X ⟶ T` is the morphism to `T`, and `hT.hom_ext f g` proves that two
morphisms to `T` are equal. Prove that two terminal objects are isomorphic. -/
@[book "exr:lim-lean-terminal"]
def LimLeanTerminal : Prop :=
  ∀ (C : Type u) [Category.{v} C] (T T' : C), IsTerminal T → IsTerminal T' → Nonempty (T ≅ T')

/-- Replace `sorry` by your proof. -/
theorem limLeanTerminal : LimLeanTerminal := by
  sorry

end Math3.Exercises.F6
