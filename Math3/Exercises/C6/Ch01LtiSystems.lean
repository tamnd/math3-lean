/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Math3.Core

/-!
# C6 Signal Processing, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of C6 Signal Processing. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C6.Ch01LtiSystems`.
-/

namespace Math3.Exercises.C6

/-- **Exercise (the energy of `2^{-n}` in Lean).** The signal `h n = 2^{-n}` for `n ≥ 0` has the
energy `4/3`. Prove this in Lean with `tsum_geometric_of_norm_lt_one`. -/
@[book "exr:ltis-lean-energy"]
def LtisLeanEnergy : Prop :=
  ∑' n : ℕ, ((1 / 2 : ℝ) ^ n) ^ 2 = 4 / 3

/-- Replace `sorry` by your proof. -/
theorem ltisLeanEnergy : LtisLeanEnergy := by
  sorry

end Math3.Exercises.C6
