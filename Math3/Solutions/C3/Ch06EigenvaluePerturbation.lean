/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Math3.Exercises.C3.Ch06EigenvaluePerturbation

/-!
# C3 Numerical Linear Algebra, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of C3 Numerical Linear Algebra, stated in
`Math3.Exercises.C3.Ch06EigenvaluePerturbation`. The proof here is complete.
-/

namespace Math3.Solutions.C3

open Math3.Exercises.C3

/-- Solution of the exercise `exr:ept-lean`.
The off-diagonal row sums are `1 < 4` and `2 < 5`. The lemma reduces the claim to these, and
`fin_cases` splits the rows. -/
@[book "exr:ept-lean"]
theorem eptLean : EptLean := by
  delta EptLean
  apply det_ne_zero_of_sum_row_lt_diag
  intro k
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  fin_cases k <;> norm_num [Fin.sum_univ_two]

end Math3.Solutions.C3
