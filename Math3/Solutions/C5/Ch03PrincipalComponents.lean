/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C5.Ch03PrincipalComponents

/-!
# C5 Data Analysis, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of C5 Data Analysis, stated in
`Math3.Exercises.C5.Ch03PrincipalComponents`. The proof here is complete.
-/

namespace Math3.Solutions.C5

open Math3.Exercises.C5
open Matrix

/-- Solution of the exercise `exr:eym-lean-trace`. The lemma
`Matrix.IsHermitian.trace_eq_sum_eigenvalues` states it with each eigenvalue cast to the scalars,
and `simpa` removes the cast. -/
@[book "exr:eym-lean-trace"]
theorem eymLeanTrace : EymLeanTrace :=
  by
    delta EymLeanTrace
    intro ι _ _ S hS
    simpa using hS.trace_eq_sum_eigenvalues

end Math3.Solutions.C5
