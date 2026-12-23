/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A5.Ch01FieldExtensions

/-!
# A5 Galois Theory, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of A5 Galois Theory, stated in
`Math3.Exercises.A5.Ch01FieldExtensions`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.A5

open Math3.Exercises.A5

/-- Solution of the exercise `exr:fext-lean-tower`.
The tower law writes $[L : F]$ as $[K : F]\,[L : K] = 2 \cdot 3$. -/
@[book "exr:fext-lean-tower"]
theorem fextLeanTower : FextLeanTower.{u} := by
  delta FextLeanTower
  intro F K L _ _ _ _ _ _ _ h1 h2
  rw [← Module.finrank_mul_finrank F K L, h1, h2]

end Math3.Solutions.A5
