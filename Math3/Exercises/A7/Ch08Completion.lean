/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Filtration
import Math3.Core

/-!
# A7 Commutative Algebra, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of A7 Commutative Algebra. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A7.Ch08Completion`.
-/

namespace Math3.Exercises.A7

/-- **Exercise (Krull's intersection theorem in Lean).** Prove the Krull intersection theorem for a
Noetherian local ring with Mathlib. -/
@[book "exr:acmp-lean"]
def AcmpLean : Prop :=
  ∀ (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R),
    I ≠ ⊤ → ⨅ n : ℕ, I ^ n = ⊥

/-- Replace `sorry` by your proof. -/
theorem acmpLean : AcmpLean := by
  sorry

end Math3.Exercises.A7
