/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F5.Ch10ArithmeticalHierarchy

/-!
# F5 Computability, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of F5 Computability, stated in
`Math3.Exercises.F5.Ch10ArithmeticalHierarchy`. The proof here is complete.
-/

namespace Math3.Solutions.F5

open Math3.Exercises.F5

/-- Solution of the exercise `exr:ahier-lean`. These are `ComputablePred.halting_problem_re` and
`ComputablePred.halting_problem` at the input `0`. -/
@[book "exr:ahier-lean"]
theorem ahierLean : AhierLean := by
  delta AhierLean
  exact ⟨ComputablePred.halting_problem_re 0, ComputablePred.halting_problem 0⟩

end Math3.Solutions.F5
