/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A1.Ch11LeastSquares

/-!
# A1 Linear Algebra, Chapter 11: solutions

The solutions of the Lean exercises of Chapter 11 of A1 Linear Algebra. Each proof here is
complete.
-/

open Matrix

namespace Math3.Solutions.A1

open Math3.A1

/-- Solution of the exercise `exr:lsq-normal-proof`. The vector `b - A (x̂ + y)` is `r - A y`,
and the expansion is `dot_sub_mulVec`. The second part is
`isLeastSquares_iff_transpose_mulVec_residual`, whose proof tries `y = s Aᵀ r` for a small `s`
and uses only this expansion. -/
@[book "exr:lsq-normal-proof"]
theorem lsqNormalProof : Math3.Exercises.A1.LsqNormalProof := by
  intro m n A b xh
  refine ⟨fun y => ?_, isLeastSquares_iff_transpose_mulVec_residual A b xh⟩
  have e : b - A *ᵥ (xh + y) = (b - A *ᵥ xh) - A *ᵥ y := by
    rw [mulVec_add]
    abel
  rw [e, dot_sub_mulVec]

/-- Solution of the exercise `exr:lsq-ata-proof`. The first two parts are
`transpose_mul_self_spec`. Since `Aᵀ A x = Aᵀ (A x)`, the space `C(Aᵀ A)` lies in `C(Aᵀ)`, and
both have the dimension `rank A`, so they are equal. Then `Aᵀ b` lies in `C(Aᵀ A)`. -/
@[book "exr:lsq-ata-proof"]
theorem lsqAtaProof : Math3.Exercises.A1.LsqAtaProof := by
  intro m n A
  obtain ⟨hN, hr, -⟩ := transpose_mul_self_spec A
  have hle : columnSpace (Aᵀ * A) ≤ columnSpace Aᵀ := by
    intro v hv
    obtain ⟨x, rfl⟩ := ((mem_columnSpace_iff _ v).1).mp hv
    exact ((mem_columnSpace_iff _ _).1).mpr ⟨A *ᵥ x, by rw [mulVec_mulVec]⟩
  have hC : columnSpace (Aᵀ * A) = columnSpace Aᵀ := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [(mem_columnSpace_iff (Aᵀ * A) 0).2, (mem_columnSpace_iff Aᵀ 0).2, ← Matrix.rank,
      ← Matrix.rank, hr, Matrix.rank_transpose]
  refine ⟨hN, hr, hC, fun b => ?_⟩
  have hb : Aᵀ *ᵥ b ∈ columnSpace (Aᵀ * A) := hC ▸ ((mem_columnSpace_iff _ _).1).mpr ⟨b, rfl⟩
  exact ((mem_columnSpace_iff _ _).1).mp hb

end Math3.Solutions.A1
