/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G5.Ch04CoveringSpaces

/-!
# G5 Algebraic Topology, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of G5 Algebraic Topology, stated in
`Math3.Exercises.G5.Ch04CoveringSpaces`. The proof here is complete.
-/

namespace Math3.Solutions.G5

open Math3.Exercises.G5

/-- Solution of the exercise `exr:covr-lean-line`.
Mathlib's theorem `AddCircle.isCoveringMap_coe` is the statement. -/
@[book "exr:covr-lean-line"]
theorem covrLeanLine : CovrLeanLine := by
  delta CovrLeanLine
  exact AddCircle.isCoveringMap_coe 1

end Math3.Solutions.G5
