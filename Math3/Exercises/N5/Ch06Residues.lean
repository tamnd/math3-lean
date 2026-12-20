/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Math3.Core

/-!
# N5 Complex Analysis, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of N5 Complex Analysis. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N5.Ch06Residues`.
-/

namespace Math3.Exercises.N5

/-- **Exercise (the Basel sum in Lean).** Mathlib states the sum of the reciprocal squares as
`hasSum_zeta_two : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (π ^ 2 / 6)`. The term `n = 0` is
`1 / 0 = 0` in Lean, so it does not change the sum. Use the lemma to prove that
`∑' n : ℕ, 1 / (n : ℝ) ^ 2 = π ^ 2 / 6`, and prove the form with `n + 1` in place of `n`, which
starts the sum at `1`. -/
@[book "exr:res-lean"]
def ResLean : Prop :=
  (∑' n : ℕ, 1 / (n : ℝ) ^ 2 = Real.pi ^ 2 / 6) ∧
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6)

/-- Replace `sorry` by your proof. -/
theorem resLean : ResLean := by
  sorry

end Math3.Exercises.N5
