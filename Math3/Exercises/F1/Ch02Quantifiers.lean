/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Group.Int.Defs
import Math3.Core

/-!
# F1 Proofs, Chapter 2: exercises

The Lean form of the exercises of Chapter 2 of F1 Proofs. Each exercise is a `def` of type `Prop`
that carries the label of the book, and next to it a stub with `sorry` for you to fill in. The
solutions are in `Math3.Solutions.F1.Ch02Quantifiers`.
-/

namespace Math3.Exercises.F1

/-- **Exercise (read four lines of Lean).** The statements of the four lines: `∃ n : ℕ,
n + n = 10`; `∀ n : ℕ, 0 + n = n`; the statement `7 * 0 = 0` in `ℤ` under the hypothesis
`∀ x : ℤ, x * 0 = 0`; and `∃ n : ℕ, n * n = 10`. Lean rejects the last line, because no natural
number has the square 10, so its negation is the fourth part here. -/
@[book "exr:quant-lean-read"]
def QuantLeanRead : Prop :=
  (∃ n : ℕ, n + n = 10) ∧ (∀ n : ℕ, 0 + n = n) ∧
    ((∀ x : ℤ, x * 0 = 0) → (7 : ℤ) * 0 = 0) ∧ ¬∃ n : ℕ, n * n = 10

/-- Replace `sorry` by your proof. -/
theorem quantLeanRead : QuantLeanRead := by
  sorry

/-- **Exercise (negations in Lean).** Prove `¬ ∀ n : ℕ, n * n ≠ 16` and
`¬ ∃ n : ℕ, n + 1 = 0`. The tactic `push Not` pushes the "not" in. -/
@[book "exr:quant-lean-push-neg"]
def QuantLeanPushNeg : Prop :=
  (¬∀ n : ℕ, n * n ≠ 16) ∧ ¬∃ n : ℕ, n + 1 = 0

/-- Replace `sorry` by your proof. -/
theorem quantLeanPushNeg : QuantLeanPushNeg := by
  sorry

end Math3.Exercises.F1
