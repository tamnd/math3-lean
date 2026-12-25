/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C4.Ch11StochasticGradient

/-!
# C4 Optimization, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of C4 Optimization, stated in
`Math3.Exercises.C4.Ch11StochasticGradient`. The proof here is complete.
-/

namespace Math3.Solutions.C4

open Math3.Exercises.C4

/-- Solution of the exercise `exr:sgd-lean-mean`.
A factor moves into a finite sum, by `Finset.mul_sum`. -/
@[book "exr:sgd-lean-mean"]
theorem sgdLeanMean : SgdLeanMean := by
  delta SgdLeanMean
  intro n g
  rw [Finset.mul_sum]

end Math3.Solutions.C4
