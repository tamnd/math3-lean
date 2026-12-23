/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Math3.Core

/-!
# C6 Signal Processing, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of C6 Signal Processing. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C6.Ch06TimeFrequency`.
-/

namespace Math3.Exercises.C6

/-- **Exercise (the Mercedes frame in Lean).** State and prove in Lean 4 with Mathlib that the
squares of the three inner products of `(x, y)` with the vectors `(1, 0)`, `(-1/2, √3/2)` and
`(-1/2, -√3/2)` add up to `3/2 (x^2 + y^2)`. The lemma `Real.sq_sqrt` helps. -/
@[book "exr:tfrq-lean"]
def TfrqLean : Prop :=
  ∀ x y : ℝ,
    x ^ 2 + (-x / 2 + √3 / 2 * y) ^ 2 + (-x / 2 - √3 / 2 * y) ^ 2 = 3 / 2 * (x ^ 2 + y ^ 2)

/-- Replace `sorry` by your proof. -/
theorem tfrqLean : TfrqLean := by
  sorry

end Math3.Exercises.C6
