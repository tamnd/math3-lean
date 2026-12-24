/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G5.Ch12Lefschetz

/-!
# G5 Algebraic Topology, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of G5 Algebraic Topology, stated in
`Math3.Exercises.G5.Ch12Lefschetz`. The proof here is complete.
-/

namespace Math3.Solutions.G5

open Math3.Exercises.G5

/-- Solution of the exercise `exr:lef-lean-cat`.
The matrix $I - A$ has the rows $(-1, -1)$ and $(-1, 0)$, and its determinant is
$0 - 1 = -1$. -/
@[book "exr:lef-lean-cat"]
theorem lefLeanCat : LefLeanCat := by
  delta LefLeanCat
  rw [Matrix.det_fin_two]
  simp

end Math3.Solutions.G5
