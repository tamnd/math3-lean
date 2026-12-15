/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A1.Ch12Symmetric

/-!
# A1 Linear Algebra, Chapter 12: solutions

The solutions of the Lean exercises of Chapter 12 of A1 Linear Algebra. Each proof here is
complete.
-/

open Matrix

namespace Math3.Solutions.A1

open Math3.A1

/-- The energy of `Cᵀ M C` at `x` is the energy of `M` at `C x`. -/
theorem energy_transpose_mul_mul {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin k) ℝ) (x : Vec k) :
    x ⬝ᵥ ((Cᵀ * M * C) *ᵥ x) = (C *ᵥ x) ⬝ᵥ (M *ᵥ (C *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- For a positive definite `M`, the matrix `Cᵀ M C` is positive definite exactly when the
columns of `C` are independent. -/
theorem isPosDef_transpose_mul_mul_iff {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosDef M) (C : Matrix (Fin n) (Fin k) ℝ) :
    IsPosDef (Cᵀ * M * C) ↔ LinearIndependent ℝ C.col := by
  rw [← mulVec_injective_iff]
  constructor
  · intro h x y hxy
    by_contra hne
    have := h.2 (x - y) (sub_ne_zero.mpr hne)
    rw [energy_transpose_mul_mul, mulVec_sub, hxy, sub_self, mulVec_zero, dotProduct_zero]
      at this
    exact lt_irrefl _ this
  · intro h
    refine ⟨?_, fun x hx => ?_⟩
    · simp [IsSymm, transpose_mul, hM.1.eq, Matrix.mul_assoc]
    · rw [energy_transpose_mul_mul]
      exact hM.2 _ fun h0 => hx (h (h0.trans (mulVec_zero C).symm))

/-- The identity matrix is positive definite. -/
theorem isPosDef_one (m : ℕ) : IsPosDef (1 : Matrix (Fin m) (Fin m) ℝ) := by
  refine ⟨transpose_one, fun x hx => ?_⟩
  rw [one_mulVec]
  exact lt_of_le_of_ne (dot_self_nonneg x) fun h0 => hx (dotProduct_self_eq_zero.mp h0.symm)

/-- Solution of the exercise `exr:sym-ata`. The energy of `Aᵀ A` at `x` is `(A x) · (A x) ≥ 0`,
and it is zero only when `A x = 0`; so `Aᵀ A` is positive definite exactly when `A x = 0` only
for `x = 0`, that is, when the columns of `A` are independent. Since `A Aᵀ = (Aᵀ)ᵀ Aᵀ`, the
matrix `A Aᵀ` is positive definite exactly when the rows of `A` are independent. Then `n`
independent columns in `ℝ^m` give `n ≤ m`, and `m` independent rows in `ℝ^n` give `m ≤ n`. -/
@[book "exr:sym-ata"]
theorem symAta : Math3.Exercises.A1.SymAta := by
  intro m n A
  have hA : ∀ {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ),
      IsPosDef (Bᵀ * B) ↔ LinearIndependent ℝ B.col := fun B => by
    rw [← isPosDef_transpose_mul_mul_iff (isPosDef_one _) B, Matrix.mul_one]
  have hAt : IsPosDef (A * Aᵀ) ↔ LinearIndependent ℝ A.row := by
    rw [← col_transpose, ← hA, transpose_transpose]
  refine ⟨⟨isSymm_transpose_mul_self A, fun x => ?_⟩, hA A, hAt, fun hmn ⟨h1, h2⟩ => hmn ?_⟩
  · rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact dot_self_nonneg _
  · have hn := ((hA A).mp h1).fintype_card_le_finrank
    have hm := (hAt.mp h2).fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at hn hm
    omega

/-- Solution of the exercise `exr:sym-sum-pd`. The energies add: `xᵀ (A + B) x = xᵀ A x + xᵀ B x`.
The inverse is Mathlib's `Matrix.PosDef.inv`. For `Cᵀ A C` the energy at `x` is the energy of
`A` at `C x`, as in `exr:sym-ata`. The product `A B = [2 1; 4 4]` is not symmetric, so it is not
positive definite. -/
@[book "exr:sym-sum-pd"]
theorem symSumPd : Math3.Exercises.A1.SymSumPd := by
  refine ⟨fun n A B hA hB => ⟨?_, ?_, fun k C => isPosDef_transpose_mul_mul_iff hA C⟩,
    ?_, ?_, ?_⟩
  · refine ⟨by simp [IsSymm, hA.1.eq, hB.1.eq], fun x hx => ?_⟩
    rw [add_mulVec, dotProduct_add]
    exact add_pos (hA.2 x hx) (hB.2 x hx)
  · exact (isPosDef_iff _).mpr ((isPosDef_iff A).mp hA).inv
  · refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x hx => ?_⟩
    have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      simp only [not_or, not_not] at h
      exact hx (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    rcases h with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (x 1)]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (x 0)]
  · refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x hx => ?_⟩
    have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      simp only [not_or, not_not] at h
      exact hx (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    rcases h with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (x 0 + x 1)]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  · rintro ⟨h, -⟩
    have := congrFun (congrFun h 0) 1
    norm_num [transpose_apply] at this

end Math3.Solutions.A1
