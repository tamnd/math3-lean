/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C8.Ch07HamiltonianMechanics

/-!
# C8 Classical Mechanics, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of C8 Classical Mechanics, stated in
`Math3.Exercises.C8.Ch07HamiltonianMechanics`. The proof here is complete.
-/

namespace Math3.Solutions.C8

open Math3.Exercises.C8

open Matrix

/-- Solution of the exercise `exr:hmec-lean`.
Take determinants in `A J Aᵀ = J`. Since `det J` is a unit, `(det A)² = 1`. For `2 × 2` matrices the
entry in the first row and the second column of `Aᵀ J A = J` is `ad - bc = 1`. Mathlib also has the
general statement `det A = 1`, as `SymplecticGroup.det_eq_one`. -/
@[book "exr:hmec-lean"]
theorem hmecLean : HmecLean := by
  delta HmecLean
  constructor
  · intro n _ _ A hA
    have h := congrArg det (SymplecticGroup.mem_iff.mp hA)
    rw [det_mul, det_mul, det_transpose] at h
    have hJ : IsUnit (J n ℝ).det := isUnit_det_J n ℝ
    have h1 : A.det * A.det = 1 := by
      apply mul_right_cancel₀ hJ.ne_zero
      linarith
    exact IsUnit.of_mul_eq_one _ h1
  · intro a b c d h
    have h01 := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    linarith

end Math3.Solutions.C8
