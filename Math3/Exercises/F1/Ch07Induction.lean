/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Math3.Core

/-!
# F1 Proofs, Chapter 7: exercises

The Lean form of the exercises of Chapter 7 of F1 Proofs. Each exercise is a `def` of type `Prop`
that carries the label of the book, and next to it a stub with `sorry` for you to fill in. The
solutions are in `Math3.Solutions.F1.Ch07Induction`.
-/

namespace Math3.Exercises.F1

open Finset

/-- **Exercise (the sum of the even numbers in Lean).** Copy the proof `odd_sum` and change only
its statement, to prove in Lean that `2 + 4 + ... + 2n = n(n + 1)`. -/
@[book "exr:ind-lean-even-sum"]
def IndLeanEvenSum : Prop :=
  ∀ n : ℕ, ∑ i ∈ range n, (2 * i + 2) = n * (n + 1)

/-- Replace `sorry` by your proof. -/
theorem indLeanEvenSum : IndLeanEvenSum := by
  sorry

/-- **Exercise (a geometric sum in Lean).** Prove in Lean the case `r = 3` of the finite
geometric sum, without division: `2 (1 + 3 + ... + 3^(n-1)) + 1 = 3^n`. -/
@[book "exr:ind-lean-geometric"]
def IndLeanGeometric : Prop :=
  ∀ n : ℕ, 2 * (∑ i ∈ range n, 3 ^ i) + 1 = 3 ^ n

/-- Replace `sorry` by your proof. -/
theorem indLeanGeometric : IndLeanGeometric := by
  sorry

end Math3.Exercises.F1
