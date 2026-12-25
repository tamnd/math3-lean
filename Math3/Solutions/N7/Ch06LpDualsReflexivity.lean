/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N7.Ch06LpDualsReflexivity

/-!
# N7 Functional Analysis, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of N7 Functional Analysis, stated in
`Math3.Exercises.N7.Ch06LpDualsReflexivity`. The proof here is complete.
-/

namespace Math3.Solutions.N7

open Math3.Exercises.N7

/-- Solution of the exercise `exr:refl-lean`.
In Mathlib, `NormedSpace.inclusionInDoubleDualLi` is the canonical embedding as a linear isometry.
Its proof that the norm is kept uses a norming functional as in `thm:hahn-norming`. A linear
isometry is one to one. -/
@[book "exr:refl-lean"]
theorem reflLean : ReflLean := by
  delta ReflLean
  intro E _ _
  exact ⟨fun x => (NormedSpace.inclusionInDoubleDualLi (E := E) ℝ).norm_map x,
    (NormedSpace.inclusionInDoubleDualLi (E := E) ℝ).injective⟩

end Math3.Solutions.N7
