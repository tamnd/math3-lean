/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A8.Ch03CharactersOrthogonality

/-!
# A8 Representations of Finite Groups, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of A8 Representations of Finite Groups, stated in
`Math3.Exercises.A8.Ch03CharactersOrthogonality`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

/-- Solution of the exercise `exr:chor-lean-char-one`.
The trace of the identity is the dimension, by `Representation.char_one`. -/
@[book "exr:chor-lean-char-one"]
theorem chorLeanCharOne : ChorLeanCharOne.{u} := by
  delta ChorLeanCharOne
  intro k G V _ _ _ _ _ ρ
  exact ρ.char_one

end Math3.Solutions.A8
