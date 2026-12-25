/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G5.Ch10CupProducts

/-!
# G5 Algebraic Topology, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of G5 Algebraic Topology, stated in
`Math3.Exercises.G5.Ch10CupProducts`. The proof here is complete.
-/

namespace Math3.Solutions.G5

open Math3.Exercises.G5

/-- Solution of the exercise `exr:cup-lean-square`.
The first part is `ExteriorAlgebra.ι_sq_zero`. For the second part, expand the square of
$x + y$, which is $0$. -/
@[book "exr:cup-lean-square"]
theorem cupLeanSquare : CupLeanSquare := by
  delta CupLeanSquare
  refine ⟨fun M _ _ x => ExteriorAlgebra.ι_sq_zero x, fun M _ _ x y => ?_⟩
  have h := ExteriorAlgebra.ι_sq_zero (R := ℤ) (x + y)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero,
    ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

end Math3.Solutions.G5
