/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A5.Ch05FiniteFields

/-!
# A5 Galois Theory, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of A5 Galois Theory, stated in
`Math3.Exercises.A5.Ch05FiniteFields`. The proof here is complete.
-/

namespace Math3.Solutions.A5

open Math3.Exercises.A5

/-- Solution of the exercise `exr:ffld-lean-generator`.
The three claims are computations in `ZMod 7`, and `decide` checks them. -/
@[book "exr:ffld-lean-generator"]
theorem ffldLeanGenerator : FfldLeanGenerator := by
  delta FfldLeanGenerator
  decide

end Math3.Solutions.A5
