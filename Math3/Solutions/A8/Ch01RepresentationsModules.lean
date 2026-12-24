/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A8.Ch01RepresentationsModules

/-!
# A8 Representations of Finite Groups, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of A8 Representations of Finite Groups, stated in
`Math3.Exercises.A8.Ch01RepresentationsModules`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

/-- Solution of the exercise `exr:rgal-lean-inverse`.
The product is $\rho(g^{-1}g) = \rho(1) = 1$. -/
@[book "exr:rgal-lean-inverse"]
theorem rgalLeanInverse : RgalLeanInverse.{u} := by
  delta RgalLeanInverse
  intro k G V _ _ _ _ ρ g
  rw [← map_mul, inv_mul_cancel, map_one]

end Math3.Solutions.A8
