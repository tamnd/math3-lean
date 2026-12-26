/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C3.Ch07QrAlgorithm

/-!
# C3 Numerical Linear Algebra, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of C3 Numerical Linear Algebra, stated in
`Math3.Exercises.C3.Ch07QrAlgorithm`. The proof here is complete.
-/

namespace Math3.Solutions.C3

open Math3.Exercises.C3 Matrix

/-- Solution of the exercise `exr:qra-lean-trace`.
Move `Q` to the front by `Matrix.trace_mul_comm`, and use `Q Qᵀ = I`. -/
@[book "exr:qra-lean-trace"]
theorem qraLeanTrace : QraLeanTrace := by
  delta QraLeanTrace
  intro n _ _ A Q
  have h : (Q : Matrix n n ℝ) * (Q : Matrix n n ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff n ℝ).mp Q.2
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

end Math3.Solutions.C3
