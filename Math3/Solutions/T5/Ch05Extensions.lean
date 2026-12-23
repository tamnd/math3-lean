/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.T5.Ch05Extensions

/-!
# T5 Local Fields, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of T5 Local Fields, stated in
`Math3.Exercises.T5.Ch05Extensions`. The proof here is complete.
-/

namespace Math3.Solutions.T5

open Math3.Exercises.T5

/-- Solution of the exercise `exr:lext-lean-spectral`.
The values on `K` are `spectralNorm_extends`. The spectral norm is multiplicative by
`isPowMul_spectralNorm`, so its square at `a` is `‖c‖`, and it is not negative. -/
@[book "exr:lext-lean-spectral"]
theorem lextLeanSpectral : LextLeanSpectral := by
  delta LextLeanSpectral
  intro K L _ _ _ _ _ _
  refine ⟨fun x => spectralNorm_extends x, fun a c h => ?_⟩
  have h2 : spectralNorm K L a ^ 2 = ‖c‖ := by
    rw [← isPowMul_spectralNorm a (by norm_num : 1 ≤ 2), h, spectralNorm_extends]
  rw [← h2, ← Real.sqrt_eq_rpow, Real.sqrt_sq (spectralNorm_nonneg a)]

end Math3.Solutions.T5
