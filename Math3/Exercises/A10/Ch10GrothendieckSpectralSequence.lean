/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of A10 Homological Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.A10.Ch10GrothendieckSpectralSequence`.
-/

universe u

open CategoryTheory Limits groupCohomology

namespace Math3.Exercises.A10

/-- **Exercise (restriction on $H^1$ in Lean).** Mathlib has the first three terms of the
inflation-restriction sequence as the short complex `H1InfRes`. Prove that the restriction to a
normal subgroup is injective on $H^1$ if the first group is $0$. -/
@[book "exr:grss-lean-restriction"]
def GrssLeanRestriction : Prop :=
  ∀ (k G : Type u) [CommRing k] [Group G] (A : Rep k G) (S : Subgroup G) [S.Normal],
    IsZero (H1InfRes A S).X₁ → Mono (H1InfRes A S).g

/-- Replace `sorry` by your proof. -/
theorem grssLeanRestriction : GrssLeanRestriction.{u} := by
  sorry

end Math3.Exercises.A10
