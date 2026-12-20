/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.ZetaValues
import Math3.Exercises.N5.Ch06Residues

/-!
# N5 Complex Analysis, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of N5 Complex Analysis, stated in
`Math3.Exercises.N5.Ch06Residues`. The proof here is complete.
-/

namespace Math3.Solutions.N5

open Math3.Exercises.N5

/-- Solution of the exercise `exr:res-lean`. The first part is `HasSum.tsum_eq`. For the second
part, `hasSum_nat_add_iff'` with `k = 1` removes the term `n = 0`, which is `1 / 0 = 0`. -/
@[book "exr:res-lean"]
theorem resLean : ResLean := by
  refine ⟨hasSum_zeta_two.tsum_eq, ?_⟩
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simpa using h

end Math3.Solutions.N5
