/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G3.Ch02GlobalPlaneCurves

/-!
# G3 Curves and Surfaces, Chapter 2: solutions

The solutions of the Lean exercises of Chapter 2 of G3 Curves and Surfaces, stated in
`Math3.Exercises.G3.Ch02GlobalPlaneCurves`. Each proof here is complete.
-/

namespace Math3.Solutions.G3

open Real Math3.Exercises.G3

/-- Solution of the exercise `exr:gpc-lean`: `∫ cos = sin(2π) - sin 0 = 0`,
`∫ sin = cos 0 - cos(2π) = 0`, and the integral of `1` is the length `2π` of the interval. -/
@[book "exr:gpc-lean"]
theorem gpcLean : GpcLean := by
  refine ⟨?_, ?_, ?_⟩
  · simp [integral_cos]
  · simp [integral_sin]
  · simp

end Math3.Solutions.G3
