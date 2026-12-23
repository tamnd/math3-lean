/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Math3.Core

/-!
# A5 Galois Theory, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of A5 Galois Theory. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A5.Ch01FieldExtensions`.
-/

universe u

namespace Math3.Exercises.A5

/-- **Exercise (the tower law in Lean).** In Mathlib the degree $[L : K]$ is
`Module.finrank K L`, a tower $F \subseteq K \subseteq L$ is given by `IsScalarTower F K L`, and
the tower law is `Module.finrank_mul_finrank`. Prove that degrees 2 and 3 in a tower give
degree 6. -/
@[book "exr:fext-lean-tower"]
def FextLeanTower : Prop :=
  ∀ (F K L : Type u) [Field F] [Field K] [Field L] [Algebra F K] [Algebra K L] [Algebra F L]
    [IsScalarTower F K L], Module.finrank F K = 2 → Module.finrank K L = 3 →
      Module.finrank F L = 6

/-- Replace `sorry` by your proof. -/
theorem fextLeanTower : FextLeanTower.{u} := by
  sorry

end Math3.Exercises.A5
