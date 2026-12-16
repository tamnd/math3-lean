/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.Real.GoldenRatio
import Math3.Core

/-!
# D1 Discrete Mathematics, Chapter 6: exercises

The Lean form of the exercises of Chapter 6 of D1 Discrete Mathematics. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.D1.Ch06RecurrenceRelations`.
-/

namespace Math3.Exercises.D1

open Real
open scoped goldenRatio

/-- **Exercise (Binet's formula in Lean).** In Lean with Mathlib, `Real.goldenRatio` is `φ` and
`Real.goldenConj` is `ψ`; the symbols `φ` and `ψ` work after `open scoped goldenRatio`. The
theorem `Real.goldenRatio_sq` says `φ ^ 2 = φ + 1`, and `Real.coe_fib_eq` says that for each
`n : ℕ`, `(Nat.fib n : ℝ) = (φ ^ n - ψ ^ n) / √5`.

1. State Binet's formula for `n = 10` in Lean, and prove it from `Real.coe_fib_eq`.
2. Prove `φ ^ 3 = 2 * φ + 1` from `Real.goldenRatio_sq` with `ring` or `linear_combination`.
3. Use `Nat.fib_add_two` to prove `Nat.fib 12 = 144` step by step, and compare with `decide`. -/
@[book "exr:rec-binet-lean"]
def RecBinetLean : Prop :=
  (Nat.fib 10 : ℝ) = (φ ^ 10 - ψ ^ 10) / √5 ∧ φ ^ 3 = 2 * φ + 1 ∧ Nat.fib 12 = 144

/-- Replace `sorry` by your proof. -/
theorem recBinetLean : RecBinetLean := by
  sorry

end Math3.Exercises.D1
