/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.Padics.PadicIntegers
import Math3.Core

/-!
# T5 Local Fields, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of T5 Local Fields. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.T5.Ch04CompleteDvrs`.
-/

namespace Math3.Exercises.T5

/-- **Exercise (the p-adic integers in Lean).** In Lean with Mathlib, prove that each nonzero
`x : ℤ_[p]` has the form `u * p ^ n` with a unit `u`, and conclude that `ℤ_[p]` is a discrete
valuation ring. Use `PadicInt.unitCoeff_spec` and
`IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization`. -/
@[book "exr:lcdv-lean-dvr"]
def LcdvLeanDvr : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    (∀ x : ℤ_[p], x ≠ 0 → ∃ (u : ℤ_[p]ˣ) (n : ℕ), x = u * (p : ℤ_[p]) ^ n) ∧
      IsDiscreteValuationRing ℤ_[p]

/-- Replace `sorry` by your proof. -/
theorem lcdvLeanDvr : LcdvLeanDvr := by
  sorry

end Math3.Exercises.T5
