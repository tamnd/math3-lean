/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N2.Ch09Lagrange

/-!
# N2 Multivariable Calculus, Chapter 9: solutions

The solutions of the Lean exercises of Chapter 9 of N2 Multivariable Calculus, stated in
`Math3.Exercises.N2.Ch09Lagrange`. Each proof here is complete.
-/

namespace Math3.Solutions.N2

open Math3.Exercises.N2

/-- Solution of the exercise `exr:lag-lean`: take `μ` and `ν` from
`IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d`. If `ν = 0`, then `μ ≠ 0` and
`μ • g' = 0`, so `g' = 0` by `smul_eq_zero`, which is false. So `ν ≠ 0`, and `c = -(μ / ν)`. -/
@[book "exr:lag-lean"]
theorem lagLean : LagLean := by
  intro E _ _ _ f g a f' g' hext hg hf hg0
  obtain ⟨μ, ν, hne, h⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d hg hf
  have hν : ν ≠ 0 := by
    rintro rfl
    have hμ : μ ≠ 0 := by
      intro hμ
      exact hne (by simp [hμ])
    rw [zero_smul, add_zero] at h
    exact hg0 ((smul_eq_zero.mp h).resolve_left hμ)
  refine ⟨-(μ / ν), ?_⟩
  have h2 : ν • f' = -(μ • g') := eq_neg_of_add_eq_zero_right h
  calc f' = ν⁻¹ • (ν • f') := by rw [smul_smul, inv_mul_cancel₀ hν, one_smul]
    _ = -(μ / ν) • g' := by
      rw [h2, smul_neg, smul_smul, div_eq_inv_mul]
      exact (neg_smul _ _).symm

end Math3.Solutions.N2
