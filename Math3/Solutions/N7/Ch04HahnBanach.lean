/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N7.Ch04HahnBanach

/-!
# N7 Functional Analysis, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of N7 Functional Analysis, stated in
`Math3.Exercises.N7.Ch04HahnBanach`. The proof here is complete.
-/

namespace Math3.Solutions.N7

open Math3.Exercises.N7

/-- Solution of the exercise `exr:hahn-lean`.
In Mathlib, `exists_dual_vector` is part 2 of `thm:hahn-norming`. Its proof uses
`exists_extension_norm_eq`, the extension with the same norm. For two points, apply it to `x - y`.
-/
@[book "exr:hahn-lean"]
theorem hahnLean : HahnLean := by
  delta HahnLean
  intro E _ _
  refine ⟨fun x hx => exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx), fun x y h => ?_⟩
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ (x - y) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  refine ⟨g, fun hxy => ?_⟩
  have h0 : g (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [hg] at h0
  exact h (sub_eq_zero.mp (norm_eq_zero.mp h0))

end Math3.Solutions.N7
