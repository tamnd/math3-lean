/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Geometry.Euclidean.Basic
import Math3.Exercises.N13.Ch11Restriction

/-!
# N13 Harmonic Analysis, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of N13 Harmonic Analysis, stated in
`Math3.Exercises.N13.Ch11Restriction`. The proof here is complete.
-/

namespace Math3.Solutions.N13

open Math3.Exercises.N13 EuclideanGeometry

/-- Solution of the exercise `exr:hrs-lean`.
In Mathlib the first part is the theorem `eq_of_dist_eq_of_dist_eq_of_finrank_eq_two` of plane
geometry. The set `circleFive` of the 12 points and the count are finite, so the kernel proves the
rest by `decide`. -/
@[book "exr:hrs-lean"]
theorem hrsLean : HrsLean := by
  delta HrsLean
  refine ⟨fun z w k l p r hzw hkl hk hl hp hk' hl' hp' =>
    eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hzw hkl hk hl hp hk' hl' hp', ?_⟩
  decide +kernel

end Math3.Solutions.N13
