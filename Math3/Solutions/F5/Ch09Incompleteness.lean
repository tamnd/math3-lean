/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F5.Ch09Incompleteness

/-!
# F5 Computability, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of F5 Computability, stated in
`Math3.Exercises.F5.Ch09Incompleteness`. The proof here is complete.
-/

namespace Math3.Solutions.F5

open Math3.Exercises.F5

/-- Solution of the exercise `exr:ginc-lean-beta`. `Nat.beta_unbeta_coe` gives the entry of index
`1` of the list, which is `7`. -/
@[book "exr:ginc-lean-beta"]
theorem gincLeanBeta : GincLeanBeta := by
  delta GincLeanBeta
  exact Nat.beta_unbeta_coe [2, 7, 1] ⟨1, by decide⟩

end Math3.Solutions.F5
