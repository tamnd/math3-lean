/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A1.Ch11LeastSquares

/-!
# A1 Linear Algebra, Chapter 11: exercises

The Lean form of the exercises of Chapter 11 of A1 Linear Algebra. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.A1.Ch11LeastSquares`.
-/

open Matrix

namespace Math3.Exercises.A1

open Math3.A1

/-- **Exercise (the normal equations from an expansion).** Prove the theorem of the normal
equations without the projection. Let `r = b - A x̂`, and expand `‖b - A (x̂ + y)‖²` for each `y`
in `ℝⁿ`. Show that `x̂` is a least squares solution exactly when `Aᵀ r = 0`.

In Lean: `‖v‖²` is the dot product `v · v`. -/
@[book "exr:lsq-normal-proof"]
def LsqNormalProof : Prop :=
  ∀ (m n : ℕ) (A : Mat m n) (b : Vec m) (xh : Vec n),
    (∀ y : Vec n, (b - A *ᵥ (xh + y)) ⬝ᵥ (b - A *ᵥ (xh + y)) =
      (b - A *ᵥ xh) ⬝ᵥ (b - A *ᵥ xh) - 2 * (y ⬝ᵥ (Aᵀ *ᵥ (b - A *ᵥ xh))) +
        (A *ᵥ y) ⬝ᵥ (A *ᵥ y)) ∧
    (IsLeastSquares A b xh ↔ Aᵀ *ᵥ (b - A *ᵥ xh) = 0)

/-- Replace `sorry` by your proof. -/
theorem lsqNormalProof : LsqNormalProof := by
  sorry

/-- **Exercise (the matrix `Aᵀ A` in detail).** For an `m × n` matrix `A`:

1. `N(Aᵀ A) = N(A)`;
2. `rank (Aᵀ A) = rank A`;
3. `C(Aᵀ A) = C(Aᵀ)`, and so `Aᵀ b` always lies in the column space of `Aᵀ A`: the normal
   equations `Aᵀ A x = Aᵀ b` always have a solution. -/
@[book "exr:lsq-ata-proof"]
def LsqAtaProof : Prop :=
  ∀ (m n : ℕ) (A : Mat m n),
    nullSpace (Aᵀ * A) = nullSpace A ∧ (Aᵀ * A).rank = A.rank ∧
      columnSpace (Aᵀ * A) = columnSpace Aᵀ ∧ ∀ b : Vec m, ∃ x, (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b

/-- Replace `sorry` by your proof. -/
theorem lsqAtaProof : LsqAtaProof := by
  sorry

end Math3.Exercises.A1
