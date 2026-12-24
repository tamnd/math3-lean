/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A8.Ch05InductionReciprocity

/-!
# A8 Representations of Finite Groups, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of A8 Representations of Finite Groups, stated in
`Math3.Exercises.A8.Ch05InductionReciprocity`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

/-- Solution of the exercise `exr:indr-lean-char-tensor`.
The character of `ρ.tprod σ` is the product of the characters, by
`Representation.char_tensor`. -/
@[book "exr:indr-lean-char-tensor"]
theorem indrLeanCharTensor : IndrLeanCharTensor.{u} := by
  delta IndrLeanCharTensor
  intro k G V W _ _ _ _ _ _ _ _ ρ σ g
  rw [Representation.char_tensor, Pi.mul_apply]

end Math3.Solutions.A8
