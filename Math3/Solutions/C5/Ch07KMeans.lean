/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C5.Ch07KMeans

/-!
# C5 Data Analysis, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of C5 Data Analysis, stated in
`Math3.Exercises.C5.Ch07KMeans`. The proof here is complete.
-/

namespace Math3.Solutions.C5

open Math3.Exercises.C5

/-- Solution of the exercise `exr:kmc-lean-midpoint`. Both sides are polynomials in `a`, `b` and `c`
with the same expansion, so `ring` proves the identity. -/
@[book "exr:kmc-lean-midpoint"]
theorem kmcLeanMidpoint : KmcLeanMidpoint :=
  by
    delta KmcLeanMidpoint
    intro a b c
    ring

end Math3.Solutions.C5
