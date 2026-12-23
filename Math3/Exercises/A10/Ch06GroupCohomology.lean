/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.FieldTheory.Galois.Notation
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of A10 Homological Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.A10.Ch06GroupCohomology`.
-/

namespace Math3.Exercises.A10

/-- **Exercise (Hilbert's Theorem 90 in Lean).** Prove Hilbert's Theorem 90 in the form of
Noether with the lemma of Mathlib. Its name begins with `groupCohomology.isMulCoboundary₁`. -/
@[book "exr:grco-lean-hilbert"]
def GrcoLeanHilbert : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (f : Gal(L/K) → Lˣ),
    (∀ g h, f (g * h) = g • f h * f g) → ∃ b : Lˣ, ∀ g, g • b / b = f g

/-- Replace `sorry` by your proof. -/
theorem grcoLeanHilbert : GrcoLeanHilbert := by
  sorry

end Math3.Exercises.A10
