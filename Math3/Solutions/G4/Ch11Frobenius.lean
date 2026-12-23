/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G4.Ch11Frobenius

/-!
# G4 Manifolds, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of G4 Manifolds, stated in
`Math3.Exercises.G4.Ch11Frobenius`. The proof here is complete.
-/

namespace Math3.Solutions.G4

open Math3.Exercises.G4

open VectorField

/-- Solution of the exercise `exr:frb-lean`.
Mathlib's `VectorField.leibniz_identity_lieBracket` applies, with the condition
`minSmoothness ℝ 2 ≤ 2` proved by `simp`. -/
@[book "exr:frb-lean"]
theorem frbLean : FrbLean := by
  delta FrbLean
  intro E _ _ U V W x hU hV hW
  exact leibniz_identity_lieBracket (by simp) hU hV hW

end Math3.Solutions.G4
