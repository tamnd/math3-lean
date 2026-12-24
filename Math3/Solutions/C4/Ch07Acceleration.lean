/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Math3.Exercises.C4.Ch07Acceleration

/-!
# C4 Optimization, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of C4 Optimization, stated in
`Math3.Exercises.C4.Ch07Acceleration`. The proof here is complete.
-/

namespace Math3.Solutions.C4

open Math3.Exercises.C4

/-- Solution of the exercise `exr:nest-lean-t-sequence`.
Let `s = √(1 + 4t²)`. Then `s² = 1 + 4t²` by `Real.sq_sqrt`, since `1 + 4t² ≥ 0`, and the left
side is `(s² - 1)/4 = t²`. `nlinarith` finds this from the hypothesis `s² = 1 + 4t²`. -/
@[book "exr:nest-lean-t-sequence"]
theorem nestLeanTSequence : NestLeanTSequence := by
  delta NestLeanTSequence
  intro t
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 4 * t ^ 2 by positivity)
  nlinarith [h]

end Math3.Solutions.C4
