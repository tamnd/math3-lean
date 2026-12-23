/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of A10 Homological Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.A10.Ch08SpectralSequences`.
-/

universe u v

open CategoryTheory Limits

namespace Math3.Exercises.A10

/-- **Exercise (a page in one row in Lean).** Let the second page of a spectral sequence be $0$
outside the row $q = 0$. Prove that its differential is $0$. -/
@[book "exr:spsq-lean-row"]
def SpsqLeanRow : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Abelian C] (E : E₂CohomologicalSpectralSequence C),
    (∀ pq : ℤ × ℤ, pq.2 ≠ 0 → IsZero ((E.page 2).X pq)) →
      ∀ pq pq' : ℤ × ℤ, (E.page 2).d pq pq' = 0

/-- Replace `sorry` by your proof. -/
theorem spsqLeanRow : SpsqLeanRow.{u, v} := by
  sorry

end Math3.Exercises.A10
