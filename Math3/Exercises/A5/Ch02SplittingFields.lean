/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Algebraic.Integral
import Math3.Core

/-!
# A5 Galois Theory, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of A5 Galois Theory. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.A5.Ch02SplittingFields`.
-/

universe u

namespace Math3.Exercises.A5

/-- **Exercise (finite extensions are algebraic in Lean).** Prove in Lean that a finite
extension $L/K$ is algebraic. Mathlib has the claim as `Algebra.IsAlgebraic.of_finite`. -/
@[book "exr:splf-lean-algebraic"]
def SplfLeanAlgebraic : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L],
    Algebra.IsAlgebraic K L

/-- Replace `sorry` by your proof. -/
theorem splfLeanAlgebraic : SplfLeanAlgebraic.{u} := by
  sorry

end Math3.Exercises.A5
