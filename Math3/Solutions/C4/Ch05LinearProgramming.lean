/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C4.Ch05LinearProgramming

/-!
# C4 Optimization, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of C4 Optimization, stated in
`Math3.Exercises.C4.Ch05LinearProgramming`. The proof here is complete.
-/

namespace Math3.Solutions.C4

open Math3.Exercises.C4
open scoped Matrix

/-- Solution of the exercise `exr:lpsx-lean-weak`.
The proof follows the gap formula of weak duality: move `A` to the other side of the inner
product, then compare the sums term by term. -/
@[book "exr:lpsx-lean-weak"]
theorem lpsxLeanWeak : LpsxLeanWeak := by
  delta LpsxLeanWeak
  intro m n A b c x y hx hAx hy
  calc b ⬝ᵥ y = y ⬝ᵥ A.mulVec x := by rw [hAx, dotProduct_comm]
    _ = A.transpose.mulVec y ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ ≤ c ⬝ᵥ x := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hy j) (hx j)

end Math3.Solutions.C4
