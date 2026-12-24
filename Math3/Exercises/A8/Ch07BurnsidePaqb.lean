/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RepresentationTheory.Character
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of A8 Representations of Finite Groups. Each
exercise is a `def` of type `Prop` that carries the label of the book, and next to it a stub with
`sorry` for you to fill in. The solution is in `Math3.Solutions.A8.Ch07BurnsidePaqb`.
-/

universe u

namespace Math3.Exercises.A8

/-- **Exercise (algebraic integers in Lean).** Mathlib proves that character values are
algebraic integers as `Representation.isIntegral_character`, and that the algebraic integers are
closed under sums and products as `IsIntegral.add` and `IsIntegral.mul`. Show that
$\chi(g)\chi(h) + \chi(gh)$ is an algebraic integer. -/
@[book "exr:bpq-lean"]
def BpqLean : Prop :=
  ∀ (k G V : Type u) [Field k] [Group G] [Finite G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) (g h : G),
      IsIntegral ℤ (ρ.character g * ρ.character h + ρ.character (g * h))

/-- Replace `sorry` by your proof. -/
theorem bpqLean : BpqLean.{u} := by
  sorry

end Math3.Exercises.A8
