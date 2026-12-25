/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C8.Ch04SmallOscillations

/-!
# C8 Classical Mechanics, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of C8 Classical Mechanics, stated in
`Math3.Exercises.C8.Ch04SmallOscillations`. The proof here is complete.
-/

namespace Math3.Solutions.C8

open Math3.Exercises.C8

open Matrix

/-- Solution of the exercise `exr:sosc-lean`.
The first statement is a lemma of Mathlib. For the second, take the dot product of `U₀ x = λ T₀ x`
with `x`. Then `λ (x · T₀ x) = x · U₀ x > 0` and `x · T₀ x > 0`, so `λ > 0`. -/
@[book "exr:sosc-lean"]
theorem soscLean : SoscLean := by
  delta SoscLean
  refine ⟨fun A hA i => hA.eigenvalues_pos i, ?_⟩
  intro n _ T U hT hU x hx c h
  have h1 := hU.dotProduct_mulVec_pos hx
  have h2 := hT.dotProduct_mulVec_pos hx
  rw [h, dotProduct_smul, smul_eq_mul] at h1
  exact pos_of_mul_pos_left h1 h2.le

end Math3.Solutions.C8
