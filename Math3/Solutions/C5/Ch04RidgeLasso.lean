/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C5.Ch04RidgeLasso

/-!
# C5 Data Analysis, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of C5 Data Analysis, stated in
`Math3.Exercises.C5.Ch04RidgeLasso`. The proof here is complete.
-/

namespace Math3.Solutions.C5

open Math3.Exercises.C5
open Matrix

/-- Solution of the exercise `exr:rgl-lean`. The Gram matrix `Xᵀ X` is positive semidefinite, `t I`
is positive definite, and the sum of the two is positive definite. -/
@[book "exr:rgl-lean"]
theorem rglLean : RglLean :=
  by
    delta RglLean
    intro n p X t ht
    have h : (Xᵀ * X).PosSemidef := by
      simpa using Matrix.posSemidef_conjTranspose_mul_self X
    exact Matrix.PosDef.posSemidef_add h (Matrix.PosDef.one.smul ht)

end Math3.Solutions.C5
