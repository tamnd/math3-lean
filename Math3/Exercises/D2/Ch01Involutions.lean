/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Basic
import Math3.Core

/-!
# D2 Combinatorics, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of D2 Combinatorics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.D2.Ch01Involutions`.
-/

namespace Math3.Exercises.D2

/-- **Exercise (involutions with weights in a ring).** Let `ι` be an involution of a finite set `A`,
and let `g : A → R` be a function into a commutative ring with `g (ι a) = -g a` for each `a` that
`ι` moves. Prove that the sum of `g` over `A` is the sum of `g` over the fixed points of `ι`.

In Lean: the explanation of the special cases is not stated. -/
@[book "exr:invol-ring-weights"]
def InvolRingWeights : Prop :=
  ∀ (α R : Type) [DecidableEq α] [CommRing R] (A : Finset α) (ι : α → α) (g : α → R),
    (∀ a ∈ A, ι a ∈ A) → (∀ a ∈ A, ι (ι a) = a) → (∀ a ∈ A, ι a ≠ a → g (ι a) = -g a) →
      ∑ a ∈ A, g a = ∑ a ∈ A with ι a = a, g a

/-- Replace `sorry` by your proof. -/
theorem involRingWeights : InvolRingWeights := by
  sorry

end Math3.Exercises.D2
