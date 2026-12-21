/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G3.Ch11MinimalSurfaces

/-!
# G3 Curves and Surfaces, Chapter 11: solutions

The solutions of the Lean exercises of Chapter 11 of G3 Curves and Surfaces, stated in
`Math3.Exercises.G3.Ch11MinimalSurfaces`. Each proof here is complete.
-/

namespace Math3.Solutions.G3

open Real Math3.Exercises.G3

/-- Solution of the exercise `exr:msf-lean`: `field_simp` clears the division by `a`, and
`Real.cosh_sq_sub_sinh_sq` gives the identity. The derivative comes from `HasDerivAt.cosh` and
`HasDerivAt.div_const`. -/
@[book "exr:msf-lean"]
theorem msfLean : MsfLean := by
  intro a z ha
  refine ⟨?_, ?_⟩
  · rw [show a * cosh (z / a) * (cosh (z / a) / a) = cosh (z / a) ^ 2 by field_simp]
    linear_combination Real.cosh_sq_sub_sinh_sq (z / a)
  · rw [(((hasDerivAt_id' (x := z)).div_const a).cosh.const_mul a).deriv]
    field_simp

end Math3.Solutions.G3
