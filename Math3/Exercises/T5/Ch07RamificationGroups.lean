/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Valuation.RamificationGroup
import Math3.Core

/-!
# T5 Local Fields, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of T5 Local Fields. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.T5.Ch07RamificationGroups`.
-/

namespace Math3.Exercises.T5

/-- **Exercise (the inertia group in Lean).** In Mathlib `A.decompositionSubgroup K` is the group
of the automorphisms of `L` over `K` that map the valuation ring `A` to itself, and
`A.inertiaSubgroup K` is the inertia group in it. Prove that the inertia group is a normal
subgroup. For the higher groups prove the main step: if $g$ is trivial modulo an ideal $I$
that the group maps to itself, then so is each conjugate of $g$. -/
@[book "exr:lrmg-lean-inertia"]
def LrmgLeanInertia : Prop :=
  (∀ (K L : Type) [Field K] [Field L] [Algebra K L] (A : ValuationSubring L),
      (A.inertiaSubgroup K).Normal) ∧
    ∀ (G R : Type) [Group G] [CommRing R] [MulSemiringAction G R] (I : Ideal R),
      (∀ g : G, ∀ x ∈ I, g • x ∈ I) → ∀ g h : G, (∀ x : R, g • x - x ∈ I) →
        ∀ x : R, (h * g * h⁻¹) • x - x ∈ I

/-- Replace `sorry` by your proof. -/
theorem lrmgLeanInertia : LrmgLeanInertia := by
  sorry

end Math3.Exercises.T5
