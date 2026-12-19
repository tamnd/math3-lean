/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N2.Ch01Rn

/-!
# N2 Multivariable Calculus, Chapter 1: solutions

The solutions of the Lean exercises of Chapter 1 of N2 Multivariable Calculus, stated in
`Math3.Exercises.N2.Ch01Rn`. Each proof here is complete.
-/

namespace Math3.Solutions.N2

open Math3.Exercises.N2

/-- Solution of the exercise `exr:rn-triangle-lean`: the triangle inequality is `norm_add_le`, and
the reverse triangle inequality is `abs_norm_sub_norm_le`. -/
@[book "exr:rn-triangle-lean"]
theorem rnTriangleLean : RnTriangleLean :=
  fun x y => ⟨norm_add_le x y, abs_norm_sub_norm_le x y⟩

end Math3.Solutions.N2
