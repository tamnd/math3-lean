/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C4.Ch02ConvexFunctions

/-!
# C4 Optimization, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of C4 Optimization, stated in
`Math3.Exercises.C4.Ch02ConvexFunctions`. The proof here is complete.
-/

namespace Math3.Solutions.C4

open Math3.Exercises.C4

/-- Solution of the exercise `exr:cvxf-lean-convex`.
`Even.convexOn_pow` gives the convexity of `x²`, `convexOn_univ_norm` gives
the convexity of `|x|`, and `ConvexOn.add` gives the sum. -/
@[book "exr:cvxf-lean-convex"]
theorem cvxfLeanConvex : CvxfLeanConvex := by
  delta CvxfLeanConvex
  exact (Even.convexOn_pow even_two).add convexOn_univ_norm

end Math3.Solutions.C4
