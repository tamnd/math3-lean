/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C5.Ch01DataMatrices

/-!
# C5 Data Analysis, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of C5 Data Analysis, stated in
`Math3.Exercises.C5.Ch01DataMatrices`. The proof here is complete.
-/

namespace Math3.Solutions.C5

open Math3.Exercises.C5
open Matrix

/-- Solution of the exercise `exr:dmx-lean`. The lemma `Matrix.posSemidef_conjTranspose_mul_self`
states it for `Xᴴ X`, and over the reals `simpa` turns the conjugate transpose into the transpose.
-/
@[book "exr:dmx-lean"]
theorem dmxLean : DmxLean :=
  by
    delta DmxLean
    intro n p X
    simpa using Matrix.posSemidef_conjTranspose_mul_self X

end Math3.Solutions.C5
