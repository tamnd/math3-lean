/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C4.Ch03OptimalityKkt

/-!
# C4 Optimization, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of C4 Optimization, stated in
`Math3.Exercises.C4.Ch03OptimalityKkt`. The proof here is complete.
-/

namespace Math3.Solutions.C4

open Math3.Exercises.C4

/-- Solution of the exercise `exr:kkt-lean-fermat`.
Mathlib's `IsLocalMin.deriv_eq_zero` is the statement. -/
@[book "exr:kkt-lean-fermat"]
theorem kktLeanFermat : KktLeanFermat := by
  delta KktLeanFermat
  exact fun _ _ h => h.deriv_eq_zero

end Math3.Solutions.C4
