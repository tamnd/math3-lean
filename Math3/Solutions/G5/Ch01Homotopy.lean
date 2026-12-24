/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G5.Ch01Homotopy

/-!
# G5 Algebraic Topology, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of G5 Algebraic Topology, stated in
`Math3.Exercises.G5.Ch01Homotopy`. The proof here is complete.
-/

namespace Math3.Solutions.G5

open Math3.Exercises.G5

/-- Solution of the exercise `exr:htpy-lean-contractible`.
Mathlib's instance for real topological vector spaces gives the contractibility of
`EuclideanSpace ℝ (Fin n)`. -/
@[book "exr:htpy-lean-contractible"]
theorem htpyLeanContractible : HtpyLeanContractible := by
  delta HtpyLeanContractible
  exact fun n => inferInstance

end Math3.Solutions.G5
