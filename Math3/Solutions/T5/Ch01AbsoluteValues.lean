/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.T5.Ch01AbsoluteValues

/-!
# T5 Local Fields, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of T5 Local Fields, stated in
`Math3.Exercises.T5.Ch01AbsoluteValues`. The proof here is complete.
-/

namespace Math3.Solutions.T5

open Math3.Exercises.T5

/-- Solution of the exercise `exr:labs-lean`.
The strong triangle inequality for the three orders of the points gives three bounds. If
`dist x y < dist y z`, the bound for `dist y z` forces `dist y z ≤ dist x z`, and the other
case is the same. -/
@[book "exr:labs-lean"]
theorem labsLean : LabsLean := by
  delta LabsLean
  intro X _ _ x y z h
  have h1 := dist_triangle_max x y z
  have h2 := dist_triangle_max x z y
  have h3 := dist_triangle_max y x z
  rw [dist_comm z y] at h2
  rw [dist_comm y x] at h3
  rcases lt_or_gt_of_ne h with hab | hab
  · rw [max_eq_right hab.le] at h1 ⊢
    refine le_antisymm h1 ?_
    rcases le_max_iff.mp h3 with h4 | h4
    · linarith
    · exact h4
  · rw [max_eq_left hab.le] at h1 ⊢
    refine le_antisymm h1 ?_
    rcases le_max_iff.mp h2 with h4 | h4
    · exact h4
    · linarith

end Math3.Solutions.T5
