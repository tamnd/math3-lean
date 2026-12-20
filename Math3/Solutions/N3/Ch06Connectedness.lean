/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N3.Ch06Connectedness

/-!
# N3 Real Analysis, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of N3 Real Analysis, stated in
`Math3.Exercises.N3.Ch06Connectedness`. The proof here is complete.
-/

namespace Math3.Solutions.N3

open Math3.Exercises.N3

/-- Solution of the exercise `exr:mcon-lean`. The three parts are `IsPreconnected.image`,
`intermediate_value_univ` and `IsPathConnected.isConnected`. -/
@[book "exr:mcon-lean"]
theorem mconLean : MconLean :=
  ⟨fun _ _ f hf => isPreconnected_Icc.image f hf.continuousOn,
    fun _ _ _ a b _ hf => intermediate_value_univ a b hf, fun _ _ _ h => h.isConnected⟩

end Math3.Solutions.N3
