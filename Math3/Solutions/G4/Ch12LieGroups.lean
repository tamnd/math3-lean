/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G4.Ch12LieGroups

/-!
# G4 Manifolds, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of G4 Manifolds, stated in
`Math3.Exercises.G4.Ch12LieGroups`. The proof here is complete.
-/

namespace Math3.Solutions.G4

open Math3.Exercises.G4

open scoped Manifold ContDiff

/-- Solution of the exercise `exr:lgp-lean`.
The instance is found by `inferInstance`, the inversion is smooth by `contMDiff_inv`, and a left
translation is the product of a constant map and the identity. -/
@[book "exr:lgp-lean"]
theorem lgpLean : LgpLean := by
  delta LgpLean
  exact ⟨inferInstance, contMDiff_inv (𝓡 1) ω, fun w ↦ contMDiff_const.mul contMDiff_id⟩

end Math3.Solutions.G4
