/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G5.Ch11PoincareDuality

/-!
# G5 Algebraic Topology, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of G5 Algebraic Topology, stated in
`Math3.Exercises.G5.Ch11PoincareDuality`. The proof here is complete.
-/

namespace Math3.Solutions.G5

open Math3.Exercises.G5

/-- Solution of the exercise `exr:pdual-lean-det`.
The determinant of a matrix of size two is $a d - b c = 0 \cdot 0 - 1 \cdot (-1) = 1$. -/
@[book "exr:pdual-lean-det"]
theorem pdualLeanDet : PdualLeanDet := by
  delta PdualLeanDet
  rw [Matrix.det_fin_two_of]
  norm_num

end Math3.Solutions.G5
