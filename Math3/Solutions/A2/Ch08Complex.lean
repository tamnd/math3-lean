/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A2.Ch08Complex

/-!
# A2 Advanced Linear Algebra, Chapter 8: solutions

The solutions of the Lean exercises of Chapter 8 of A2 Advanced Linear Algebra, stated in
`Math3.Exercises.A2.Ch08Complex`. Each proof here is complete.
-/

namespace Math3.Solutions.A2

open scoped InnerProductSpace
open Math3.Exercises.A2

/-- Solution of the exercise `exr:cip-polarization-real`: expand `‖u + v‖²` and `‖u - v‖²` with
`norm_add_sq_real` and `norm_sub_sq_real`, and subtract. -/
@[book "exr:cip-polarization-real"]
theorem cipPolarizationReal : CipPolarizationReal := by
  intro E _ _ u v
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

/-- Solution of the exercise `exr:cip-kernel-range`: if `T^* T v = 0`, then
`⟨Tv, Tv⟩ = ⟨v, T^* T v⟩ = 0`, so `Tv = 0`. -/
@[book "exr:cip-kernel-range"]
theorem cipKernelRange : CipKernelRange := by
  intro V W _ _ _ _ _ _ T
  ext v
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro h
    have h' : ⟪T v, T v⟫_ℂ = 0 := by
      rw [← LinearMap.adjoint_inner_right, h, inner_zero_right]
    exact inner_self_eq_zero.mp h'
  · intro h
    rw [h, map_zero]

end Math3.Solutions.A2
