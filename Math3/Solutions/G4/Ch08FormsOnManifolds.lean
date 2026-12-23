/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G4.Ch08FormsOnManifolds

/-!
# G4 Manifolds, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of G4 Manifolds, stated in
`Math3.Exercises.G4.Ch08FormsOnManifolds`. The proof here is complete.
-/

namespace Math3.Solutions.G4

open Math3.Exercises.G4

/-- Solution of the exercise `exr:dfm-lean`.
Mathlib's `extDeriv_extDeriv` applies, with the condition `minSmoothness ℝ 2 ≤ 2` proved by
`simp`. -/
@[book "exr:dfm-lean"]
theorem dfmLean : DfmLean := by
  delta DfmLean
  intro E _ _ k ω hω
  exact extDeriv_extDeriv hω (by simp)

end Math3.Solutions.G4
