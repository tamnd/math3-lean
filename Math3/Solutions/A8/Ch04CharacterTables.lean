/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A8.Ch04CharacterTables

/-!
# A8 Representations of Finite Groups, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of A8 Representations of Finite Groups, stated in
`Math3.Exercises.A8.Ch04CharacterTables`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

/-- Solution of the exercise `exr:ctab-lean-commuting`.
This is Mathlib's `card_comm_eq_card_conjClasses_mul_card`. -/
@[book "exr:ctab-lean-commuting"]
theorem ctabLeanCommuting : CtabLeanCommuting.{u} := by
  delta CtabLeanCommuting
  intro G _ _
  exact card_comm_eq_card_conjClasses_mul_card G

end Math3.Solutions.A8
