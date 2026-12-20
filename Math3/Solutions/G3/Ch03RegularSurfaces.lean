/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G3.Ch03RegularSurfaces

/-!
# G3 Curves and Surfaces, Chapter 3: solutions

The solutions of the Lean exercises of Chapter 3 of G3 Curves and Surfaces, stated in
`Math3.Exercises.G3.Ch03RegularSurfaces`. Each proof here is complete.
-/

namespace Math3.Solutions.G3

open Real Math3.Exercises.G3

/-- Solution of the exercise `exr:rsf-lean`: the first part clears the denominator `u^2 + v^2 + 1 >
0` with `field_simp` and ends with `ring`. The second part is `(1 + w^2)(sin^2 t + cos^2 t) - w^2 =
1`. -/
@[book "exr:rsf-lean"]
theorem rsfLean : RsfLean := by
  intro u v
  have hD : u ^ 2 + v ^ 2 + 1 ≠ 0 := by positivity
  refine ⟨?_, fun t w => ?_⟩
  · field_simp
    ring
  · linear_combination (1 + w ^ 2) * sin_sq_add_cos_sq t

end Math3.Solutions.G3
