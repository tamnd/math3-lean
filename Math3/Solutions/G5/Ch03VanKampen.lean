/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G5.Ch03VanKampen

/-!
# G5 Algebraic Topology, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of G5 Algebraic Topology, stated in
`Math3.Exercises.G5.Ch03VanKampen`. The proof here is complete.
-/

namespace Math3.Solutions.G5

open Math3.Exercises.G5

/-- Solution of the exercise `exr:svk-lean-commutator`.
Equality in `FreeGroup (Fin 2)` is decidable, so `decide` computes the reduced words of the two
sides and sees that they differ. -/
@[book "exr:svk-lean-commutator"]
theorem svkLeanCommutator : SvkLeanCommutator := by
  delta SvkLeanCommutator
  decide

end Math3.Solutions.G5
