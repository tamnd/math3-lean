/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G3.Ch09LocalGaussBonnet

/-!
# G3 Curves and Surfaces, Chapter 9: solutions

The solutions of the Lean exercises of Chapter 9 of G3 Curves and Surfaces, stated in
`Math3.Exercises.G3.Ch09LocalGaussBonnet`. Each proof here is complete.
-/

namespace Math3.Solutions.G3

open EuclideanGeometry Math3.Exercises.G3

/-- Solution of the exercise `exr:lgb-lean`: the three angles of the triangle add up to `π` by
`angle_add_angle_add_angle_eq_pi`, and `linarith` gives the sum of the exterior angles. -/
@[book "exr:lgb-lean"]
theorem lgbLean : LgbLean := by
  intro A B C hAB _ _
  have h := angle_add_angle_add_angle_eq_pi C hAB.symm
  linarith

end Math3.Solutions.G3
