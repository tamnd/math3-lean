/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Lp.lpSpace
import Math3.Core

/-!
# N7 Functional Analysis, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of N7 Functional Analysis. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N7.Ch01BanachSpaces`.
-/

namespace Math3.Exercises.N7

open scoped ENNReal

/-- **Exercise (the sequence spaces are complete, in Lean).** In Lean with Mathlib, let `p : ℝ≥0∞`
with `[Fact (1 ≤ p)]`. Prove `CompleteSpace (lp (fun _ : ℕ => ℝ) p)`, the case of real sequences in
`thm:bsp-ellp-complete`. -/
@[book "exr:bsp-lean"]
def BspLean : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], CompleteSpace (lp (fun _ : ℕ => ℝ) p)

/-- Replace `sorry` by your proof. -/
theorem bspLean : BspLean := by
  sorry

end Math3.Exercises.N7
