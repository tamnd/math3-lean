/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.Linarith
import Math3.Exercises.G12.Ch04LieCorrespondence

/-!
# G12 Lie Groups, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of G12 Lie Groups, stated in
`Math3.Exercises.G12.Ch04LieCorrespondence`. The proof here is complete.
-/

namespace Math3.Solutions.G12

open Math3.Exercises.G12

open scoped Quaternion

/-- Solution of the exercise `exr:lcor-lean-kernel`.
Let `q = a + bi + cj + dk` with `a² + b² + c² + d² = 1`. The coefficient of `i` in `q i q̄` is
`a² + b² - c² - d²`, and it is `1`, so `c = d = 0`. The coefficient of `j` in `q j q̄` is
`a² - b² + c² - d² = 1`, so `b = 0`. Then `a² = 1`. -/
@[book "exr:lcor-lean-kernel"]
theorem lcorLeanKernel : LcorLeanKernel := by
  delta LcorLeanKernel
  intro q hq h
  have h1 := congrArg QuaternionAlgebra.imI (h ⟨0, 1, 0, 0⟩)
  have h2 := congrArg QuaternionAlgebra.imJ (h ⟨0, 0, 1, 0⟩)
  rw [Quaternion.normSq_def'] at hq
  simp only [Quaternion.imI_mul, Quaternion.re_mul, mul_zero, mul_one, zero_sub, sub_zero,
    QuaternionAlgebra.imI_star, mul_neg, neg_mul, neg_neg, add_zero, Quaternion.re_star,
    Quaternion.imJ_mul, sub_self, zero_add, QuaternionAlgebra.imK_star, Quaternion.imK_mul,
    QuaternionAlgebra.imJ_star] at h1 h2
  have hb : q.imI ^ 2 = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imK]
  have hc : q.imJ ^ 2 = 0 := by nlinarith [sq_nonneg q.imJ, sq_nonneg q.imK]
  have hd : q.imK ^ 2 = 0 := by nlinarith [sq_nonneg q.imJ, sq_nonneg q.imK]
  have ha : (q.re - 1) * (q.re + 1) = 0 := by nlinarith
  have hb' := pow_eq_zero_iff two_ne_zero |>.1 hb
  have hc' := pow_eq_zero_iff two_ne_zero |>.1 hc
  have hd' := pow_eq_zero_iff two_ne_zero |>.1 hd
  rcases mul_eq_zero.1 ha with h3 | h3
  · left
    have h4 : q.re = 1 := by linarith
    ext <;> simp [h4, hb', hc', hd']
  · right
    have h4 : q.re = -1 := by linarith
    ext <;> simp [h4, hb', hc', hd']

end Math3.Solutions.G12
