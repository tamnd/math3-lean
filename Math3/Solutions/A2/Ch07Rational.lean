/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A2.Ch07Rational

/-!
# A2 Advanced Linear Algebra, Chapter 7: solutions

The solutions of the Lean exercises of Chapter 7 of A2 Advanced Linear Algebra, stated in
`Math3.Exercises.A2.Ch07Rational`. Each proof here is complete.
-/

namespace Math3.Solutions.A2

open Polynomial Math3.Exercises.A2

/-- Solution of the exercise `exr:rcf-lean`: by `Matrix.charpoly_fin_two`, the characteristic
polynomial is `X ^ 2 - C (trace) * X + C (det)`. The trace is `-a₁` and the determinant is
`a₀`. -/
@[book "exr:rcf-lean"]
theorem rcfLean : RcfLean := by
  intro a₀ a₁
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp

end Math3.Solutions.A2
