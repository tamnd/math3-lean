/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N3.Ch01MetricSpaces

/-!
# N3 Real Analysis, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of N3 Real Analysis, stated in
`Math3.Exercises.N3.Ch01MetricSpaces`. The proof here is complete.
-/

namespace Math3.Solutions.N3

open Math3.Exercises.N3

/-- Solution of the exercise `exr:ms-hamming-lean`. The three facts are `hammingDist_triangle`,
`hammingDist_comm` and `hammingDist_self`. -/
@[book "exr:ms-hamming-lean"]
theorem msHammingLean : MsHammingLean :=
  fun _ => ⟨fun u v w => hammingDist_triangle u v w, fun u v => hammingDist_comm u v,
    fun u => hammingDist_self u⟩

end Math3.Solutions.N3
