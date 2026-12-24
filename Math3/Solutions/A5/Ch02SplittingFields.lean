/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A5.Ch02SplittingFields

/-!
# A5 Galois Theory, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of A5 Galois Theory, stated in
`Math3.Exercises.A5.Ch02SplittingFields`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.A5

open Math3.Exercises.A5

/-- Solution of the exercise `exr:splf-lean-algebraic`.
A finite extension is algebraic by `Algebra.IsAlgebraic.of_finite`. -/
@[book "exr:splf-lean-algebraic"]
theorem splfLeanAlgebraic : SplfLeanAlgebraic.{u} := by
  delta SplfLeanAlgebraic
  intro K L _ _ _ _
  exact Algebra.IsAlgebraic.of_finite K L

end Math3.Solutions.A5
