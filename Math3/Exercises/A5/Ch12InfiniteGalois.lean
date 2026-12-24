/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.FieldTheory.Galois.Infinite
import Math3.Core

/-!
# A5 Galois Theory, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of A5 Galois Theory. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A5.Ch12InfiniteGalois`.
-/

universe u v

namespace Math3.Exercises.A5

/-- **Exercise (the fixing subgroup determines the field in Lean).** Prove in Lean that two
intermediate fields of a Galois extension with the same fixing subgroup are equal. -/
@[book "exr:igal-lean"]
def IgalLean : Prop :=
  ∀ (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K] [IsGalois k K]
    (L M : IntermediateField k K), L.fixingSubgroup = M.fixingSubgroup → L = M

/-- Replace `sorry` by your proof. -/
theorem igalLean : IgalLean.{u, v} := by
  sorry

end Math3.Exercises.A5
