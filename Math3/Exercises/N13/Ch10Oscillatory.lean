/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Set.Card
import Math3.Core

/-!
# N13 Harmonic Analysis, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of N13 Harmonic Analysis. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.N13.Ch10Oscillatory`.
-/

namespace Math3.Exercises.N13

/-- **Exercise (the integer points in a disc in Lean).** Prove in Lean that the disc of radius
$10$ contains exactly $317$ integer points. -/
@[book "exr:hos-lean"]
def HosLean : Prop :=
  {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 ≤ 100}.ncard = 317

/-- Replace `sorry` by your proof. -/
theorem hosLean : HosLean := by
  sorry

end Math3.Exercises.N13
