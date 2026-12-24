/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A8.Ch11ModularRepresentations

/-!
# A8 Representations of Finite Groups, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of A8 Representations of Finite Groups, stated in
`Math3.Exercises.A8.Ch11ModularRepresentations`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

/-- Solution of the exercise `exr:modr-frobenius-lean`.
The first two claims are `add_pow_char`, for `R` and for `ZMod p`, and the third is
`ZMod.natCast_self`. -/
@[book "exr:modr-frobenius-lean"]
theorem modrFrobeniusLean : ModrFrobeniusLean.{u} := by
  delta ModrFrobeniusLean
  refine ⟨fun R _ p _ _ x y => ?_, fun p _ x y => ?_, fun p => ZMod.natCast_self p⟩
  · rw [add_pow_char]
  · rw [add_pow_char]

end Math3.Solutions.A8
