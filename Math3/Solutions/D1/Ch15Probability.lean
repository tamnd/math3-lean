/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.D1.Ch15Probability
import Mathlib.Tactic.Ring

/-!
# D1 Discrete Mathematics, Chapter 15: solutions

The solutions of the Lean exercises of Chapter 15 of D1 Discrete Mathematics, stated in
`Math3.Exercises.D1.Ch15Probability`. Each proof here is complete.
-/

namespace Math3.Solutions.D1

open Math3.Exercises.D1

/-- Solution of the exercise `exr:dp-lean-linearity`. Part 1 is `Finset.sum_add_distrib` after
`mul_add`, part 2 is `Finset.mul_sum` after a swap of the factors, and part 3 turns
`p ω * (if ω ∈ A then 1 else 0)` into `if ω ∈ A then p ω else 0` and sums over `A`. No step uses
`p ≥ 0` or `∑ p = 1`: linearity holds for any weights. -/
@[book "exr:dp-lean-linearity"]
theorem dpLeanLinearity : DpLeanLinearity := by
  intro Ω _ _ p X Y c A
  refine ⟨?_, ?_, ?_⟩
  · simp only [dpExpect, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · simp only [dpExpect, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring
  · simp only [dpExpect, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1
    ext ω
    simp

end Math3.Solutions.D1
