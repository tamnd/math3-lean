/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A1.Ch13Svd

/-!
# A1 Linear Algebra, Chapter 13: solutions

The solutions of the Lean exercises of Chapter 13 of A1 Linear Algebra. Each proof here is
complete.
-/

open Matrix

namespace Math3.Solutions.A1

open Math3.A1

/-- Solution of the exercise `exr:svd-transpose`. From an SVD `A = U Σ Vᵀ` we get the SVD
`Aᵀ = V Σᵀ Uᵀ` with the same numbers on the diagonal, so the singular values agree. The two
conditions `A v = σ u` and `Aᵀ u = σ v` only swap places. Then `‖Aᵀ‖ = σ₁ = ‖A‖`, and for
invertible `A` both condition numbers are `σ₁ / σₙ`. -/
@[book "exr:svd-transpose"]
theorem svdTranspose : Math3.Exercises.A1.SvdTranspose := by
  have hval : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ),
      svdValue Aᵀ k = svdValue A k := fun m n A k => by
    obtain ⟨U, V, h⟩ := svd_exists A
    exact h.transpose.svdValue_eq k
  refine ⟨fun m n A => ⟨hval m n A, fun σ v u => ?_, ?_⟩, fun n A hA => ?_⟩
  · simp only [IsSingularPair, transpose_transpose]
    tauto
  · rw [(norm_sigma Aᵀ).1, (norm_sigma A).1, hval]
  · rw [svdCond_eq hA, svdCond_eq ((Matrix.isUnit_transpose (A := A)).mpr hA), hval, hval]

/-- Solution of the exercise `exr:svd-norm-sigma`. Orthogonal factors do not change the Frobenius
norm, so `‖A‖_F = ‖U Σ Vᵀ‖_F = ‖Σ‖_F = √(σ₁² + ⋯ + σ_p²)`; this is the second part of
`norm_sigma`. Squaring gives the claim. -/
@[book "exr:svd-norm-sigma"]
theorem svdNormSigma : Math3.Exercises.A1.SvdNormSigma := by
  intro m n A
  rw [(norm_sigma A).2.1, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]

end Math3.Solutions.A1
