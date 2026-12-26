/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Math3.Exercises.C3.Ch01NormsConditioning

/-!
# C3 Numerical Linear Algebra, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of C3 Numerical Linear Algebra, stated in
`Math3.Exercises.C3.Ch01NormsConditioning`. The proof here is complete.
-/

namespace Math3.Solutions.C3

open Math3.Exercises.C3

/-- Solution of the exercise `exr:cond-lean-hilbert`.
The product is checked entry by entry, and `Matrix.inv_eq_left_inv` turns it into the inverse. -/
@[book "exr:cond-lean-hilbert"]
theorem condLeanHilbert : CondLeanHilbert := by
  delta CondLeanHilbert
  have h : condK2 * condH2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [condK2, condH2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  exact ⟨h, Matrix.inv_eq_left_inv h, by norm_num [abs_of_pos]⟩

end Math3.Solutions.C3
