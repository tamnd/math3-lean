/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Math3.Exercises.F6.Ch07AdjointFunctorTheorems

/-!
# F6 Category Theory, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of F6 Category Theory, stated in
`Math3.Exercises.F6.Ch07AdjointFunctorTheorems`. The proof here is complete.
-/

namespace Math3.Solutions.F6

open CategoryTheory Limits Math3.Exercises.F6

/-- Solution of the exercise `exr:aft-lean`. The first part is Mathlib's
`isRightAdjoint_of_preservesLimits_of_solutionSetCondition`, which also needs
`LocallySmall.{v} D`; Lean finds it as an instance, since the morphisms of `D` lie in
`Type v`. The second part is `solutionSetCondition_of_isRightAdjoint`. -/
@[book "exr:aft-lean"]
theorem aftLean : AftLean :=
  ⟨fun _ _ _ _ _ G _ hG => isRightAdjoint_of_preservesLimits_of_solutionSetCondition G hG,
    fun _ _ _ _ G _ => solutionSetCondition_of_isRightAdjoint G⟩

end Math3.Solutions.F6
