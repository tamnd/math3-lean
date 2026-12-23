/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G4.Ch05VectorFieldsFlows

/-!
# G4 Manifolds, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of G4 Manifolds, stated in
`Math3.Exercises.G4.Ch05VectorFieldsFlows`. The proof here is complete.
-/

namespace Math3.Solutions.G4

open Math3.Exercises.G4

/-- Solution of the exercise `exr:vff-lean`.
Mathlib's `VectorField.lieBracket_swap` is this statement for every normed space. -/
@[book "exr:vff-lean"]
theorem vffLean : VffLean := by
  delta VffLean
  intro V W x
  exact VectorField.lieBracket_swap

end Math3.Solutions.G4
