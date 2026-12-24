/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A8.Ch07BurnsidePaqb

/-!
# A8 Representations of Finite Groups, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of A8 Representations of Finite Groups, stated in
`Math3.Exercises.A8.Ch07BurnsidePaqb`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

/-- Solution of the exercise `exr:bpq-lean`.
Each value is integral by `Representation.isIntegral_character`, and sums and products of
integral elements are integral. -/
@[book "exr:bpq-lean"]
theorem bpqLean : BpqLean.{u} := by
  delta BpqLean
  intro k G V _ _ _ _ _ _ ρ g h
  exact ((ρ.isIntegral_character g).mul (ρ.isIntegral_character h)).add
    (ρ.isIntegral_character (g * h))

end Math3.Solutions.A8
