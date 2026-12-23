/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G4.Ch04PartitionsWhitney

/-!
# G4 Manifolds, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of G4 Manifolds, stated in
`Math3.Exercises.G4.Ch04PartitionsWhitney`. The proof here is complete.
-/

namespace Math3.Solutions.G4

open Math3.Exercises.G4
open Set
open scoped Manifold ContDiff

/-- Solution of the exercise `exr:pou-lean`.
Mathlib's smooth Urysohn lemma `exists_contMDiffMap_zero_one_of_isClosed` applies with the model
`𝓘(ℝ, ℝ)` of `ℝ`. -/
@[book "exr:pou-lean"]
theorem pouLean : PouLean := by
  delta PouLean
  intro s t hs ht hd
  exact exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℝ) hs ht hd

end Math3.Solutions.G4
