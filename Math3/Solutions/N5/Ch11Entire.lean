/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Math3.Exercises.N5.Ch11Entire

/-!
# N5 Complex Analysis, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of N5 Complex Analysis, stated in
`Math3.Exercises.N5.Ch11Entire`. The proof here is complete.
-/

namespace Math3.Solutions.N5

open Filter Topology Math3.Exercises.N5

/-- Solution of the exercise `exr:ent-lean-euler`. The first part is
`Complex.tendsto_euler_sin_prod`. At `z = 1/2` the limit is `sin (π/2) = 1`. -/
@[book "exr:ent-lean-euler"]
theorem entLeanEuler : EntLeanEuler := by
  have h2 : Complex.sin (Real.pi * (1 / 2 : ℂ)) = 1 := by
    rw [show (Real.pi : ℂ) * (1 / 2) = Real.pi / 2 by ring, Complex.sin_pi_div_two]
  exact ⟨Complex.tendsto_euler_sin_prod,
    (Complex.tendsto_euler_sin_prod (1 / 2)).mono_right (le_of_eq (congrArg 𝓝 h2))⟩

end Math3.Solutions.N5
