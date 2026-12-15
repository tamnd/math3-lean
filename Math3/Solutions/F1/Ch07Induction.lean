/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Ring
import Math3.Exercises.F1.Ch07Induction

/-!
# F1 Proofs, Chapter 7: solutions

The solutions of the Lean exercises of Chapter 7 of F1 Proofs. Each proof here is complete.
-/

namespace Math3.Solutions.F1

open Finset

/-- Solution of the exercise `exr:ind-lean-even-sum`. The proof of `odd_sum` works without
change. In the step, `ring` closes the goal `k * (k + 1) + (2 * k + 2) = (k + 1) * (k + 1 + 1)`.
-/
@[book "exr:ind-lean-even-sum"]
theorem indLeanEvenSum : Math3.Exercises.F1.IndLeanEvenSum := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    ring

/-- Solution of the exercise `exr:ind-lean-geometric`. After the rewrites with `sum_range_succ`
and `pow_succ`, the rewrite `← ih` replaces each `3 ^ k` by `2 * (∑ i ∈ range k, 3 ^ i) + 1`.
Then both sides are polynomials in the one sum, and `ring` checks that they are equal. -/
@[book "exr:ind-lean-geometric"]
theorem indLeanGeometric : Math3.Exercises.F1.IndLeanGeometric := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ, ← ih]
    ring

end Math3.Solutions.F1
