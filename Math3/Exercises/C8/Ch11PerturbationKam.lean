/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Math3.Core

/-!
# C8 Classical Mechanics, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of C8 Classical Mechanics. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C8.Ch11PerturbationKam`.
-/

namespace Math3.Exercises.C8

/-- **Exercise (Dirichlet's theorem for two frequencies in Lean).** For `ν = (1, x)` the pigeonhole
proof of `prop:kam-dirichlet` can give a `z` with `0 < z₂ ≤ N`. Prove this in Lean. Look for
`Real.exists_int_int_abs_mul_sub_le` in Mathlib. -/
@[book "exr:kam-lean"]
def KamLean : Prop :=
  ∀ (x : ℝ) (N : ℕ), 0 < N → ∃ a b : ℤ, 0 < b ∧ b ≤ N ∧ |a + b * x| ≤ 1 / (N + 1)

/-- Replace `sorry` by your proof. -/
theorem kamLean : KamLean := by
  sorry

end Math3.Exercises.C8
