/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A5.Ch10ComputingGaloisGroups

/-!
# A5 Galois Theory, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of A5 Galois Theory, stated in
`Math3.Exercises.A5.Ch10ComputingGaloisGroups`. The proof here is complete.
-/

namespace Math3.Solutions.A5

open Math3.Exercises.A5

/-- Solution of the exercise `exr:cgal-lean-cubic-disc`.
The discriminant is a formula in the four coefficients, and `norm_num` evaluates it. -/
@[book "exr:cgal-lean-cubic-disc"]
theorem cgalLeanCubicDisc : CgalLeanCubicDisc := by
  delta CgalLeanCubicDisc
  norm_num [Cubic.discr]

end Math3.Solutions.A5
