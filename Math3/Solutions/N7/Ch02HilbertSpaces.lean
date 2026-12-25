/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N7.Ch02HilbertSpaces

/-!
# N7 Functional Analysis, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of N7 Functional Analysis, stated in
`Math3.Exercises.N7.Ch02HilbertSpaces`. The proof here is complete.
-/

namespace Math3.Solutions.N7

open Math3.Exercises.N7

/-- Solution of the exercise `exr:hilb-lean`.
Mathlib states the law for a real inner product space as `parallelogram_law_with_norm`, with the
field `ℝ` as an explicit argument. -/
@[book "exr:hilb-lean"]
theorem hilbLean : HilbLean := by
  delta HilbLean
  intro E _ _ x y
  exact parallelogram_law_with_norm ℝ x y

end Math3.Solutions.N7
