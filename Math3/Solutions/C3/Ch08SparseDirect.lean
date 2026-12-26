/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C3.Ch08SparseDirect

/-!
# C3 Numerical Linear Algebra, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of C3 Numerical Linear Algebra, stated in
`Math3.Exercises.C3.Ch08SparseDirect`. The proof here is complete.
-/

namespace Math3.Solutions.C3

open Math3.Exercises.C3

/-- Solution of the exercise `exr:spm-lean-count`.
Both statements are about finitely many entries, so `decide` checks them; `Matrix.IsSymm.ext`
turns the 81 equations `a j i = a i j` into `gridA.IsSymm`. -/
@[book "exr:spm-lean-count"]
theorem spmLeanCount : SpmLeanCount := by
  delta SpmLeanCount
  constructor
  · decide
  · have h : ∀ p ∈ (Finset.univ : Finset (Fin 9 × Fin 9)), gridA p.2 p.1 = gridA p.1 p.2 := by
      decide
    exact Matrix.IsSymm.ext fun i j => h (i, j) (Finset.mem_univ _)

end Math3.Solutions.C3
