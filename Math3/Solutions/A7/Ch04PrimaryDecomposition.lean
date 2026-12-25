/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A7.Ch04PrimaryDecomposition

/-!
# A7 Commutative Algebra, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of A7 Commutative Algebra, stated in
`Math3.Exercises.A7.Ch04PrimaryDecomposition`. The proof here is complete.
-/

namespace Math3.Solutions.A7

open Math3.Exercises.A7

/-- Solution of the exercise `exr:pdec-lean`.
The library proves the statement as `Ideal.isPrime_radical`. -/
@[book "exr:pdec-lean"]
theorem pdecLean : PdecLean := by
  delta PdecLean
  intro R _ I hI
  exact Ideal.isPrime_radical hI

end Math3.Solutions.A7
