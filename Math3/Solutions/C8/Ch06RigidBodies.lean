/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C8.Ch06RigidBodies

/-!
# C8 Classical Mechanics, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of C8 Classical Mechanics, stated in
`Math3.Exercises.C8.Ch06RigidBodies`. The proof here is complete.
-/

namespace Math3.Solutions.C8

open Math3.Exercises.C8

/-- Solution of the exercise `exr:rigb-lean`.
The first two facts are the definitions of the two groups, in the form of the two named theorems.
For the third, the transpose of `Rᵀ A` is `Aᵀ R`, and the sum of the two is zero. -/
@[book "exr:rigb-lean"]
theorem rigbLean : RigbLean := by
  delta RigbLean
  refine ⟨fun R h => (Matrix.mem_orthogonalGroup_iff' _ _).mp h,
    fun R h => (Matrix.mem_specialOrthogonalGroup_iff.mp h).2, fun R A h => ?_⟩
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact eq_neg_of_add_eq_zero_left h

end Math3.Solutions.C8
