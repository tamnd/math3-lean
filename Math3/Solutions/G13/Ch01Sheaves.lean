/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G13.Ch01Sheaves

/-!
# G13 Schemes, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of G13 Schemes, stated in
`Math3.Exercises.G13.Ch01Sheaves`. The proof here is complete.
-/

namespace Math3.Solutions.G13

open Math3.Exercises.G13

/-- Solution of the exercise `exr:lrs-lean-field`.
If `f a` is a unit, then `a ≠ 0`, since `0` is not a unit of the local ring
`R`. So `a` is a unit of the field `K`. -/
@[book "exr:lrs-lean-field"]
theorem lrsLeanField : LrsLeanField := by
  delta LrsLeanField
  intro K R _ _ _ f
  refine ⟨fun a ha => ?_⟩
  rcases eq_or_ne a 0 with rfl | h
  · rw [map_zero] at ha
    exact absurd ha not_isUnit_zero
  · exact h.isUnit

end Math3.Solutions.G13
