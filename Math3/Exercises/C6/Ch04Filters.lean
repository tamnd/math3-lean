/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Math3.Core

/-!
# C6 Signal Processing, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of C6 Signal Processing. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C6.Ch04Filters`.
-/

namespace Math3.Exercises.C6

/-- **Exercise (the geometric series in Lean).** The filter `y n = x n + a y (n-1)` has the taps
`a^n` for `n ≥ 0`, and its response at `ω = 0` is their sum. State and prove in Lean that for a
real number `x` with `|x| < 1` the series `∑ n, x^n` converges and has the sum `1 / (1 - x)`.

Here is the statement: `HasSum f s` says that the series converges and that its sum is `s`. -/
@[book "exr:fltr-lean"]
def FltrLean : Prop :=
  ∀ x : ℝ, |x| < 1 → HasSum (fun n : ℕ => x ^ n) (1 / (1 - x))

/-- Replace `sorry` by your proof. -/
theorem fltrLean : FltrLean := by
  sorry

end Math3.Exercises.C6
