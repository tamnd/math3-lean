/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G3.Ch01SpaceCurves

/-!
# G3 Curves and Surfaces, Chapter 1: solutions

The solutions of the Lean exercises of Chapter 1 of G3 Curves and Surfaces, stated in
`Math3.Exercises.G3.Ch01SpaceCurves`. Each proof here is complete.
-/

namespace Math3.Solutions.G3

open Matrix Math3.Exercises.G3

/-- Solution of the exercise `exr:scv-lean`: the first two parts are `dot_self_cross` and
`dot_cross_self`. The third part is the identity of Lagrange `cross_dot_cross`:
`(T × N) · (T × N) = (T · T)(N · N) - (T · N)^2 = 1`. -/
@[book "exr:scv-lean"]
theorem scvLean : ScvLean := by
  intro T N hT hN hTN
  refine ⟨?_, ?_, ?_⟩
  · rw [dotProduct_comm (T ⨯₃ N) T]
    exact dot_self_cross T N
  · rw [dotProduct_comm (T ⨯₃ N) N]
    exact dot_cross_self T N
  · rw [cross_dot_cross, dotProduct_comm N T, hT, hN, hTN]
    norm_num

end Math3.Solutions.G3
