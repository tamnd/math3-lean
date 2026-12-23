/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.Padics.RingHoms
import Math3.Core

/-!
# T5 Local Fields, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of T5 Local Fields. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.T5.Ch11HilbertSymbol`.
-/

namespace Math3.Exercises.T5

/-- **Exercise (three squares over the 2-adic numbers in Lean).** Prove in Lean that
$\langle 1, 1, 1 \rangle$ has no nontrivial zero over $\mathbb{Q}_2$. Divide by the
coordinate with the largest absolute value, and look at the residues modulo $4$ with the map
`PadicInt.toZModPow 2`. -/
@[book "exr:lqfm-lean-three-squares"]
def LqfmLeanThreeSquares : Prop :=
  ∀ x y z : ℚ_[2], x ^ 2 + y ^ 2 + z ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0

/-- Replace `sorry` by your proof. -/
theorem lqfmLeanThreeSquares : LqfmLeanThreeSquares := by
  sorry

end Math3.Exercises.T5
