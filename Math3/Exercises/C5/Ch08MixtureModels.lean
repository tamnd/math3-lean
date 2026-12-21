/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Math3.Core

/-!
# C5 Data Analysis, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of C5 Data Analysis. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.C5.Ch08MixtureModels`.
-/

namespace Math3.Exercises.C5

/-- **Exercise (the logarithm in Lean).** In Lean with Mathlib, prove `log x ≤ x - 1` for `x > 0`,
the inequality behind Gibbs' inequality and the M step. Mathlib has it as
`Real.log_le_sub_one_of_pos`. Give also a proof from `y + 1 ≤ e^y`, which is `Real.add_one_le_exp`,
at `y = log x`. -/
@[book "exr:gmm-lean-log"]
def GmmLeanLog : Prop :=
  ∀ x : ℝ, 0 < x → Real.log x ≤ x - 1

/-- Replace `sorry` by your proof. -/
theorem gmmLeanLog : GmmLeanLog := by
  sorry

end Math3.Exercises.C5
