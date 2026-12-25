/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N7.Ch07WeakTopologies

/-!
# N7 Functional Analysis, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of N7 Functional Analysis, stated in
`Math3.Exercises.N7.Ch07WeakTopologies`. The proof here is complete.
-/

namespace Math3.Solutions.N7

open Math3.Exercises.N7

/-- Solution of the exercise `exr:wtop-lean`.
`WeakDual ℝ E` is the dual with the weak-star topology, and `WeakDual.toStrongDual` is the identity
map to the dual with the norm. So the set is the closed unit ball of the dual, seen in the weak-star
topology. Mathlib proves the theorem by Tychonoff's theorem, as the book does. -/
@[book "exr:wtop-lean"]
theorem wtopLean : WtopLean := by
  delta WtopLean
  intro E _ _
  exact WeakDual.isCompact_closedBall (𝕜 := ℝ) 0 1

end Math3.Solutions.N7
