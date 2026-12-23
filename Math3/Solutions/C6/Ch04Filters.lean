/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C6.Ch04Filters

/-!
# C6 Signal Processing, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of C6 Signal Processing, stated in
`Math3.Exercises.C6.Ch04Filters`. The proof here is complete.
-/

namespace Math3.Solutions.C6

open Math3.Exercises.C6

/-- Solution of the exercise `exr:fltr-lean`. Mathlib writes the sum as `(1 - x)⁻¹`, and `one_div`
changes the form. -/
@[book "exr:fltr-lean"]
theorem fltrLean : FltrLean := by
  delta FltrLean
  intro x h
  have s : Summable (fun n : ℕ => x ^ n) := summable_geometric_of_abs_lt_one h
  have t : ∑' n : ℕ, x ^ n = 1 / (1 - x) := by
    rw [tsum_geometric_of_abs_lt_one h, one_div]
  exact t ▸ s.hasSum

end Math3.Solutions.C6
