/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C8.Ch01NewtonTwoBody

/-!
# C8 Classical Mechanics, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of C8 Classical Mechanics, stated in
`Math3.Exercises.C8.Ch01NewtonTwoBody`. The proof here is complete.
-/

namespace Math3.Solutions.C8

open Math3.Exercises.C8

/-- Solution of the exercise `exr:nwtn-lean-torque`.
The map `crossProduct x` is linear, so `map_smul` turns `crossProduct x (c • x)` into `c •
crossProduct x x`. Then `cross_self` gives `c • 0`, and `smul_zero` gives `0`. -/
@[book "exr:nwtn-lean-torque"]
theorem nwtnLeanTorque : NwtnLeanTorque := by
  delta NwtnLeanTorque
  intro x c
  rw [map_smul, cross_self, smul_zero]

end Math3.Solutions.C8
