/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Math3.Exercises.N5.Ch12GammaZeta

/-!
# N5 Complex Analysis, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of N5 Complex Analysis, stated in
`Math3.Exercises.N5.Ch12GammaZeta`. The proof here is complete.
-/

namespace Math3.Solutions.N5

open Math3.Exercises.N5

/-- Solution of the exercise `exr:gz-lean`. At `s = 1/2` the reflection formula gives
`Γ(1/2)² = π / sin(π/2) = π`. At `s = 1/4` it gives `π / sin(π/4) = π / (√2/2) = π √2`. -/
@[book "exr:gz-lean"]
theorem gzLean : GzLean := by
  constructor
  · have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2)
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
      show (Real.pi : ℂ) * (1 / 2) = Real.pi / 2 by ring, Complex.sin_pi_div_two, div_one] at h
    rw [sq, h]
  · have h := Real.Gamma_mul_Gamma_one_sub (1 / 4)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show Real.pi * (1 / 4) = Real.pi / 4 by ring,
      Real.sin_pi_div_four] at h
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h0 : Real.sqrt 2 ≠ 0 := by positivity
    rw [h, div_div_eq_mul_div, div_eq_iff h0, mul_assoc, h2]

end Math3.Solutions.N5
