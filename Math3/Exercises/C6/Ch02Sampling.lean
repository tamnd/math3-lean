/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Math3.Core

/-!
# C6 Signal Processing, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of C6 Signal Processing. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C6.Ch02Sampling`.
-/

namespace Math3.Exercises.C6

/-- **Exercise (the sinc function in Lean).** Mathlib's `Real.sinc x` is `sin x / x` with the value
`1` at `0`. State and prove in Lean that `|sinc x| ≤ 1` for all `x`, that the value at `0` is
`1`, and that `Real.sinc (π * n)` is `0` for each integer `n ≠ 0`.

Here is the statement: the three facts, joined by `∧`. -/
@[book "exr:smpl-lean"]
def SmplLean : Prop :=
  (∀ x : ℝ, |Real.sinc x| ≤ 1) ∧ Real.sinc 0 = 1 ∧
    ∀ n : ℤ, n ≠ 0 → Real.sinc (Real.pi * n) = 0

/-- Replace `sorry` by your proof. -/
theorem smplLean : SmplLean := by
  sorry

end Math3.Exercises.C6
