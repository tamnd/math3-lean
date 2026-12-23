/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.T5.Ch08DifferentDiscriminant

/-!
# T5 Local Fields, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of T5 Local Fields, stated in
`Math3.Exercises.T5.Ch08DifferentDiscriminant`. The proof here is complete.
-/

open Polynomial NumberField

namespace Math3.Solutions.T5

open Math3.Exercises.T5

/-- Solution of the exercise `exr:ldif-lean-gaussian`.
The derivative of the minimal polynomial at `x` is `2 * x`, which lies in the different.
Since `x ^ 2 = -1`, we have `2 = (2 * x) * (-x)`. -/
@[book "exr:ldif-lean-gaussian"]
theorem ldifLeanGaussian : LdifLeanGaussian := by
  delta LdifLeanGaussian
  intro L _ _ x hx hm
  have h := aeval_derivative_mem_differentIdeal (A := ℤ) (K := ℚ) (L := L) x hx
  rw [hm] at h
  have h' : 2 * x ∈ differentIdeal ℤ (𝓞 L) := by simpa [map_ofNat] using h
  have hx2 : x ^ 2 + 1 = 0 := by
    have := minpoly.aeval ℤ x
    rw [hm] at this
    simpa using this
  have e : (2 : 𝓞 L) = 2 * x * -x := by linear_combination 2 * hx2
  rw [e]
  exact Ideal.mul_mem_right _ _ h'

end Math3.Solutions.T5
