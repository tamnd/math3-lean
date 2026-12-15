/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.LinearCombination
import Math3.Exercises.F1.Ch08Integers

/-!
# F1 Proofs, Chapter 8: solutions

The solutions of the Lean exercises of Chapter 8 of F1 Proofs. Each proof here is complete.
-/

namespace Math3.Solutions.F1

open Math3.Exercises.F1

/-- Solution of the exercise `exr:div-lean-division`. The witnesses are `a / b` and `a % b`, and
`b (a / b) + a % b = a` gives the equation. -/
@[book "exr:div-lean-division"]
theorem divLeanDivision : Math3.Exercises.F1.DivLeanDivision := by
  intro a b hb
  refine ⟨a / b, a % b, ?_, Int.emod_nonneg a hb.ne', Int.emod_lt_of_pos a hb⟩
  linear_combination -(Int.mul_ediv_add_emod a b)

/-- Solution of the exercise `exr:div-lean-gcd`. For `b = 0` both sides are `a`. Otherwise
`euclidGcd a b = euclidGcd b (a % b) = gcd b (a % b) = gcd a b`. The `decreasing_by` line proves
that the algorithm stops. -/
@[book "exr:div-lean-gcd"]
theorem divLeanGcd : Math3.Exercises.F1.DivLeanGcd := by
  intro a b
  induction a, b using euclidGcd.induct with
  | case1 a =>
    rw [euclidGcd]
    simp
  | case2 a b h ih =>
    rw [euclidGcd]
    simp only [h, ↓reduceIte]
    rw [ih, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

end Math3.Solutions.F1
