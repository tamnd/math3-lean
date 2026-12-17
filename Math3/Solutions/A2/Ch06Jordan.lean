/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A2.Ch06Jordan

/-!
# A2 Advanced Linear Algebra, Chapter 6: solutions

The solutions of the Lean exercises of Chapter 6 of A2 Advanced Linear Algebra, stated in
`Math3.Exercises.A2.Ch06Jordan`. Each proof here is complete.
-/

namespace Math3.Solutions.A2

open Math3.Exercises.A2

/-- Solution of the exercise `exr:jor-lean`: compute `N3 ^ 2` and `N3 ^ 3` entry by entry. The
entry `(0, 2)` of `N3 ^ 2` is `1`, so `N3 ^ 2 ≠ 0`. -/
@[book "exr:jor-lean"]
theorem jorLean : JorLean := by
  have h2 : jorN3 ^ 2 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jorN3, sq, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨?_, ?_⟩
  · rw [pow_succ, h2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jorN3, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [h2]
    intro h
    have := congrFun (congrFun h 0) 2
    simp at this

end Math3.Solutions.A2
