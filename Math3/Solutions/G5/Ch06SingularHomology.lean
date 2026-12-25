/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G5.Ch06SingularHomology

/-!
# G5 Algebraic Topology, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of G5 Algebraic Topology, stated in
`Math3.Exercises.G5.Ch06SingularHomology`. The proof here is complete.
-/

namespace Math3.Solutions.G5

open Math3.Exercises.G5

/-- Solution of the exercise `exr:shom-lean-triangle`.
Each entry of the product is a sum of three products of integers, and `simp` computes it. -/
@[book "exr:shom-lean-triangle"]
theorem shomLeanTriangle : ShomLeanTriangle := by
  delta ShomLeanTriangle
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triangleD1, triangleD2, Matrix.mul_apply, Fin.sum_univ_three]

end Math3.Solutions.G5
