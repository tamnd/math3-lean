/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Math3.Core

/-!
# G13 Schemes, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of G13 Schemes. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G13.Ch05Morphisms`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace Math3.Exercises.G13

/-- **Exercise (finite means integral and of finite type).** State and prove in Lean that a
morphism of schemes is finite exactly when it is integral and locally of finite type. -/
@[book "exr:mph-lean"]
def MphLean : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsFinite f ↔ IsIntegralHom f ∧ LocallyOfFiniteType f

/-- Replace `sorry` by your proof. -/
theorem mphLean : MphLean.{u} := by
  sorry

end Math3.Exercises.G13
