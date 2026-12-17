/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A2.Ch09Spectral

/-!
# A2 Advanced Linear Algebra, Chapter 9: solutions

The solutions of the Lean exercises of Chapter 9 of A2 Advanced Linear Algebra, stated in
`Math3.Exercises.A2.Ch09Spectral`. Each proof here is complete.
-/

namespace Math3.Solutions.A2

open scoped ComplexConjugate
open Math3.Exercises.A2

/-- Solution of the exercise `exr:spec-normal-poly`: the adjoint of `T - c` is `T^* - conj c`,
and `T^*`, `T`, `conj c` and `c` commute with each other. -/
@[book "exr:spec-normal-poly"]
theorem specNormalPoly : SpecNormalPoly := by
  intro V _ _ _ T hT c
  have hadj : LinearMap.adjoint (T - c • 1) = LinearMap.adjoint T - conj c • 1 := by
    rw [map_sub, LinearMap.adjoint.map_smulₛₗ]
    congr 2
    exact LinearMap.adjoint_id
  rw [hadj]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hT]
  module

end Math3.Solutions.A2
