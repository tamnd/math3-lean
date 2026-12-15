/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A1.Ch12Symmetric

/-!
# A1 Linear Algebra, Chapter 12: exercises

The Lean form of the exercises of Chapter 12 of A1 Linear Algebra. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solutions are in `Math3.Solutions.A1.Ch12Symmetric`.
-/

open Matrix

namespace Math3.Exercises.A1

open Math3.A1

/-- **Exercise (the matrix `Aᵀ A`).** Let `A` be an `m × n` real matrix.

1. Show that `Aᵀ A` is positive semidefinite.
2. Show that `Aᵀ A` is positive definite if and only if the columns of `A` are independent.
3. When is `A Aᵀ` positive definite? Can `Aᵀ A` and `A Aᵀ` both be positive definite when
   `m ≠ n`?

In Lean: the answer to the third part is that `A Aᵀ` is positive definite exactly when the rows
of `A` are independent, and that `Aᵀ A` and `A Aᵀ` are never both positive definite when
`m ≠ n`. -/
@[book "exr:sym-ata"]
def SymAta : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
    IsPosSemidef (Aᵀ * A) ∧
    (IsPosDef (Aᵀ * A) ↔ LinearIndependent ℝ A.col) ∧
    (IsPosDef (A * Aᵀ) ↔ LinearIndependent ℝ A.row) ∧
    (m ≠ n → ¬ (IsPosDef (Aᵀ * A) ∧ IsPosDef (A * Aᵀ)))

/-- Replace `sorry` by your proof. -/
theorem symAta : SymAta := by
  sorry

/-- **Exercise (sums and inverses of positive definite matrices).** Let `A` and `B` be positive
definite `n × n` matrices.

1. Show that `A + B` is positive definite.
2. Show that `A⁻¹` is positive definite.
3. Let `C` be `n × k`. Show that `Cᵀ A C` is positive definite if and only if the columns of `C`
   are independent.
4. Is `A B` positive definite? Try `A = [1 0; 0 4]` and `B = [2 1; 1 1]`.

In Lean: the answer to the fourth part is no, and the statement is that `A B` is not positive
definite for these two matrices. -/
@[book "exr:sym-sum-pd"]
def SymSumPd : Prop :=
  (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), IsPosDef A → IsPosDef B →
    IsPosDef (A + B) ∧ IsPosDef A⁻¹ ∧
    ∀ (k : ℕ) (C : Matrix (Fin n) (Fin k) ℝ),
      IsPosDef (Cᵀ * A * C) ↔ LinearIndependent ℝ C.col) ∧
  IsPosDef !![(1 : ℝ), 0; 0, 4] ∧ IsPosDef !![(2 : ℝ), 1; 1, 1] ∧
  ¬ IsPosDef (!![(1 : ℝ), 0; 0, 4] * !![(2 : ℝ), 1; 1, 1])

/-- Replace `sorry` by your proof. -/
theorem symSumPd : SymSumPd := by
  sorry

end Math3.Exercises.A1
