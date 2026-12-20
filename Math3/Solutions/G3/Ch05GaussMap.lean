/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G3.Ch05GaussMap

/-!
# G3 Curves and Surfaces, Chapter 5: solutions

The solutions of the Lean exercises of Chapter 5 of G3 Curves and Surfaces, stated in
`Math3.Exercises.G3.Ch05GaussMap`. Each proof here is complete.
-/

namespace Math3.Solutions.G3

open Real Matrix Math3.Exercises.G3

/-- Solution of the exercise `exr:gmap-lean`: the discriminant is `(a - c)^2 + 4b^2`, and the sum is
`(k₁ + k₂)(sin^2 θ + cos^2 θ)`. -/
@[book "exr:gmap-lean"]
theorem gmapLean : GmapLean := by
  intro a b c k₁ k₂ θ
  refine ⟨?_, ?_⟩
  · rw [trace_fin_two_of, det_fin_two_of]
    nlinarith [sq_nonneg (a - c), sq_nonneg b]
  · rw [cos_add_pi_div_two, sin_add_pi_div_two]
    linear_combination (k₁ + k₂) * sin_sq_add_cos_sq θ

end Math3.Solutions.G3
