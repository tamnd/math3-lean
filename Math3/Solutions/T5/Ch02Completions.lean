/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.T5.Ch02Completions

/-!
# T5 Local Fields, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of T5 Local Fields, stated in
`Math3.Exercises.T5.Ch02Completions`. The proof here is complete.
-/

open Filter Topology

namespace Math3.Solutions.T5

open Math3.Exercises.T5

/-- Solution of the exercise `exr:lcmp-lean`.
By `NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero` the series is summable, and the
sum is the limit of the partial sums. -/
@[book "exr:lcmp-lean"]
theorem lcmpLean : LcmpLean := by
  delta LcmpLean
  intro K _ _ _ a h
  rw [← Nat.cofinite_eq_atTop] at h
  have hs : Summable a := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero h
  exact ⟨_, hs.hasSum.tendsto_sum_nat⟩

end Math3.Solutions.T5
