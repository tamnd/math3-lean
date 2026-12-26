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
import Math3.Exercises.C3.Ch03LuCholesky

/-!
# C3 Numerical Linear Algebra, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of C3 Numerical Linear Algebra, stated in
`Math3.Exercises.C3.Ch03LuCholesky`. The proof here is complete.
-/

namespace Math3.Solutions.C3

open Math3.Exercises.C3

/-- Solution of the exercise `exr:luc-lean-lu`.
`Matrix.mul_fin_two` writes each product entry by entry, and `norm_num` checks the entries. -/
@[book "exr:luc-lean-lu"]
theorem lucLeanLu : LucLeanLu := by
  delta LucLeanLu
  constructor <;> rw [Matrix.mul_fin_two] <;> norm_num

end Math3.Solutions.C3
