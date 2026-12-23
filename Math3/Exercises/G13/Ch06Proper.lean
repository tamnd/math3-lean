/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Math3.Core

/-!
# G13 Schemes, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of G13 Schemes. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G13.Ch06Proper`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace Math3.Exercises.G13

/-- **Exercise (closed immersions are proper).** State and prove in Lean that a closed
immersion of schemes is proper. Give the three parts of the definition of `IsProper`: separated,
universally closed and locally of finite type. -/
@[book "exr:vlc-lean"]
def VlcLean : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f],
    IsSeparated f ∧ UniversallyClosed f ∧ LocallyOfFiniteType f

/-- Replace `sorry` by your proof. -/
theorem vlcLean : VlcLean.{u} := by
  sorry

end Math3.Exercises.G13
