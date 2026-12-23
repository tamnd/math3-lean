/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C6.Ch05ZTransform

/-!
# C6 Signal Processing, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of C6 Signal Processing, stated in
`Math3.Exercises.C6.Ch05ZTransform`. The proof here is complete.
-/

namespace Math3.Solutions.C6

open Math3.Exercises.C6

/-- Solution of the exercise `exr:ztrf-lean`. The square of the modulus is `Re² + Im²`, that is
`(2 + cos x)^2 + sin^2 x = 5 + 4 cos x`. -/
@[book "exr:ztrf-lean"]
theorem ztrfLean : ZtrfLean := by
  delta ZtrfLean
  intro x
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.re_ofNat, Complex.im_ofNat]
  nlinarith [Real.sin_sq_add_cos_sq x]

end Math3.Solutions.C6
