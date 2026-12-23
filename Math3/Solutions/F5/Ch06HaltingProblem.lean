/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F5.Ch06HaltingProblem

/-!
# F5 Computability, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of F5 Computability, stated in
`Math3.Exercises.F5.Ch06HaltingProblem`. The proof here is complete.
-/

namespace Math3.Solutions.F5

open Math3.Exercises.F5

/-- Solution of the exercise `exr:halt-lean`. This is `ComputablePred.halting_problem` at the input
`0`. -/
@[book "exr:halt-lean"]
theorem haltLean : HaltLean := by
  delta HaltLean
  exact ComputablePred.halting_problem 0

end Math3.Solutions.F5
