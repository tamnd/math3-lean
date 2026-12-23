/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G4.Ch06VectorBundles

/-!
# G4 Manifolds, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of G4 Manifolds, stated in
`Math3.Exercises.G4.Ch06VectorBundles`. The proof here is complete.
-/

namespace Math3.Solutions.G4

open Math3.Exercises.G4

/-- Solution of the exercise `exr:vbd-lean`.
Mathlib's instance `Bundle.Trivial.vectorBundle` is this statement. -/
@[book "exr:vbd-lean"]
theorem vbdLean : VbdLean := by
  delta VbdLean
  intro B F _ _ _
  exact Bundle.Trivial.vectorBundle ℝ B F

end Math3.Solutions.G4
