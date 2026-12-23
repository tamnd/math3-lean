/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G4.Ch03SubmersionsImmersions

/-!
# G4 Manifolds, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of G4 Manifolds, stated in
`Math3.Exercises.G4.Ch03SubmersionsImmersions`. The proof here is complete.
-/

namespace Math3.Solutions.G4

open Math3.Exercises.G4
open Metric Module
open scoped Manifold ContDiff

/-- Solution of the exercise `exr:sie-lean`.
This is Mathlib's lemma `contMDiff_coe_sphere`. -/
@[book "exr:sie-lean"]
theorem sieLean : SieLean := by
  delta SieLean
  intro E _ _ n _
  exact contMDiff_coe_sphere

end Math3.Solutions.G4
