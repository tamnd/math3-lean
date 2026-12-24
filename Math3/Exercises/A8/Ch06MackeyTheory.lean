/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.DoubleCoset
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of A8 Representations of Finite Groups. Each
exercise is a `def` of type `Prop` that carries the label of the book, and next to it a stub with
`sorry` for you to fill in. The solution is in `Math3.Solutions.A8.Ch06MackeyTheory`.
-/

universe u

namespace Math3.Exercises.A8

/-- **Exercise (a double coset in Lean).** Mathlib writes the double coset $HaK$ as
`DoubleCoset.doubleCoset a H K`. Show that $a$ lies in its own double coset. -/
@[book "exr:mck-lean-double-coset"]
def MckLeanDoubleCoset : Prop :=
  ∀ (G : Type u) [Group G] (H K : Subgroup G) (a : G),
    a ∈ DoubleCoset.doubleCoset a (H : Set G) K

/-- Replace `sorry` by your proof. -/
theorem mckLeanDoubleCoset : MckLeanDoubleCoset.{u} := by
  sorry

end Math3.Exercises.A8
