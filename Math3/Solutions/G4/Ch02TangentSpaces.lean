/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G4.Ch02TangentSpaces

/-!
# G4 Manifolds, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of G4 Manifolds, stated in
`Math3.Exercises.G4.Ch02TangentSpaces`. The proof here is complete.
-/

namespace Math3.Solutions.G4

open Math3.Exercises.G4
open scoped Manifold

/-- Solution of the exercise `exr:tgt-lean`.
This is Mathlib's lemma `mfderiv_id`. -/
@[book "exr:tgt-lean"]
theorem tgtLean : TgtLean := by
  delta TgtLean
  exact mfderiv_id

end Math3.Solutions.G4
