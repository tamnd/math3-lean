/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C5.Ch08MixtureModels

/-!
# C5 Data Analysis, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of C5 Data Analysis, stated in
`Math3.Exercises.C5.Ch08MixtureModels`. The proof here is complete.
-/

namespace Math3.Solutions.C5

open Math3.Exercises.C5

/-- Solution of the exercise `exr:gmm-lean-log`. The first proof is `Real.log_le_sub_one_of_pos hx`.
The proof below is the second: at `y = log x`, `log x + 1 ≤ exp (log x) = x`. -/
@[book "exr:gmm-lean-log"]
theorem gmmLeanLog : GmmLeanLog :=
  by
    delta GmmLeanLog
    intro x hx
    have h := Real.add_one_le_exp (Real.log x)
    rw [Real.exp_log hx] at h
    linarith

end Math3.Solutions.C5
