/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.FieldTheory.Galois.Basic
import Math3.Core

/-!
# A5 Galois Theory, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of A5 Galois Theory. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A5.Ch06FundamentalTheorem`.
-/

universe u

namespace Math3.Exercises.A5

/-- **Exercise (the number of automorphisms in Lean).** Prove in Lean that a Galois extension
of degree 6 has exactly 6 automorphisms. -/
@[book "exr:ftgt-lean-card-aut"]
def FtgtLeanCardAut : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
    Module.finrank K L = 6 → Nat.card (L ≃ₐ[K] L) = 6

/-- Replace `sorry` by your proof. -/
theorem ftgtLeanCardAut : FtgtLeanCardAut.{u} := by
  sorry

end Math3.Exercises.A5
