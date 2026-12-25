/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N7.Ch01BanachSpaces

/-!
# N7 Functional Analysis, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of N7 Functional Analysis, stated in
`Math3.Exercises.N7.Ch01BanachSpaces`. The proof here is complete.
-/

namespace Math3.Solutions.N7

open Math3.Exercises.N7

/-- Solution of the exercise `exr:bsp-lean`.
In Mathlib, `lp E p` is the space of the functions `f` with `f i` in `E i` whose norms have a
summable `p`-th power. The instance `lp.completeSpace` makes it complete when each `E i` is complete
and `1 ≤ p`. -/
@[book "exr:bsp-lean"]
theorem bspLean : BspLean := by
  delta BspLean
  intro p _
  infer_instance

end Math3.Solutions.N7
