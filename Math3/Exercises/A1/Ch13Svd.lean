/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A1.Ch13Svd

/-!
# A1 Linear Algebra, Chapter 13: exercises

The Lean form of the exercises of Chapter 13 of A1 Linear Algebra. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solutions are in `Math3.Solutions.A1.Ch13Svd`.
-/

open Matrix

namespace Math3.Exercises.A1

open Math3.A1

/-- **Exercise (the SVD of the transpose).** Show that `A` and `Aᵀ` have the same positive
singular values, with the roles of the left and right singular vectors switched. Conclude that
`‖Aᵀ‖ = ‖A‖`, and `κ(Aᵀ) = κ(A)` for square invertible `A`.

In Lean: `A` and `Aᵀ` have the same singular values `svdValue`, `(v, u)` is a pair of singular
vectors of `A` for `σ` exactly when `(u, v)` is one of `Aᵀ`, and the spectral norms and the
condition numbers agree. -/
@[book "exr:svd-transpose"]
def SvdTranspose : Prop :=
  (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
    (∀ k, svdValue Aᵀ k = svdValue A k) ∧
    (∀ (σ : ℝ) (v : Vec n) (u : Vec m), IsSingularPair A σ v u ↔ IsSingularPair Aᵀ σ u v) ∧
    specNorm Aᵀ = specNorm A) ∧
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A → svdCond Aᵀ = svdCond A

/-- Replace `sorry` by your proof. -/
theorem svdTranspose : SvdTranspose := by
  sorry

/-- **Exercise (the Frobenius norm and the singular values).** Prove the Frobenius part of
`thm:norm-sigma`: `‖A‖_F² = σ₁² + ⋯ + σ_p²`, where `p = min(m, n)`.

In Lean: the singular values are indexed from `0`, so the sum runs over `range (min m n)`. -/
@[book "exr:svd-norm-sigma"]
def SvdNormSigma : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
    frobNorm A ^ 2 = ∑ i ∈ Finset.range (min m n), svdValue A i ^ 2

/-- Replace `sorry` by your proof. -/
theorem svdNormSigma : SvdNormSigma := by
  sorry

end Math3.Exercises.A1
