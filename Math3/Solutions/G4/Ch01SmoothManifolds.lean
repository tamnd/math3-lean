/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G4.Ch01SmoothManifolds

/-!
# G4 Manifolds, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of G4 Manifolds, stated in
`Math3.Exercises.G4.Ch01SmoothManifolds`. The proof here is complete.
-/

namespace Math3.Solutions.G4

open Math3.Exercises.G4
open scoped Manifold

/-- Solution of the exercise `exr:smf-lean`.
Mathlib's instance `EuclideanSpace.instIsManifoldSphere` gives the first part, and
`mem_chart_source` gives the second. -/
@[book "exr:smf-lean"]
theorem smfLean : SmfLean := by
  delta SmfLean
  exact ⟨inferInstance, fun p => mem_chart_source _ p⟩

end Math3.Solutions.G4
