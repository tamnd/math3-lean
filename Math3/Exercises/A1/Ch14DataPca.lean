/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A1.Ch14DataPca

/-!
# A1 Linear Algebra, Chapter 14: exercises

The Lean form of the exercises of Chapter 14 of A1 Linear Algebra. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solutions are in `Math3.Solutions.A1.Ch14DataPca`.
-/

open Matrix

namespace Math3.Exercises.A1

open Math3.A1

/-- **Exercise (the covariance matrix is positive semidefinite).** Let `X` be an `N × d` data
matrix with the covariance matrix `S`.

1. Prove that `S` is symmetric and positive semidefinite.
2. Prove that `S` is invertible if and only if `rank X_c = d`, and that `S` is singular when
   `N ≤ d`.
3. Prove that `S w = 0` if and only if all the points lie in the affine hyperplane
   `{x : w · (x - m) = 0}`, for `w ≠ 0`.

In Lean: `N ≥ 2`, and the points are the rows `X i` with the mean `m = dataMean X`. -/
@[book "exr:pca-covariance-psd"]
def PcaCovariancePsd : Prop :=
  ∀ (N d : ℕ) (X : Mat N d), 2 ≤ N →
    IsPosSemidef (sampleCov X) ∧
    (IsUnit (sampleCov X) ↔ (dataCentred X).rank = d) ∧
    (N ≤ d → ¬ IsUnit (sampleCov X)) ∧
    ∀ w : Vec d, w ≠ 0 →
      (sampleCov X *ᵥ w = 0 ↔ ∀ i, w ⬝ᵥ (X i - dataMean X) = 0)

/-- Replace `sorry` by your proof. -/
theorem pcaCovariancePsd : PcaCovariancePsd := by
  sorry

/-- **Exercise (the total variance).**

1. Prove that the total variance satisfies `tr S = ‖X_c‖_F² / (N - 1) = λ_1 + ... + λ_d`.
2. Let `Q` be an orthogonal `d × d` matrix. The data `X Q` has the rows `Qᵀ x_i`: the same points
   in new orthonormal axes. Prove that its covariance matrix is `Qᵀ S Q`, and that its total
   variance is `tr S`.

In Lean: `‖X_c‖_F²` is the sum of the squares of the entries of `X_c`, and the eigenvalues
`λ_k` are the diagonal of a spectral decomposition `S = Q Λ Qᵀ` of Chapter 12. -/
@[book "exr:pca-trace"]
def PcaTrace : Prop :=
  ∀ (N d : ℕ) (X : Mat N d),
    trace (sampleCov X) = (∑ i, ∑ j, dataCentred X i j ^ 2) / ((N : ℝ) - 1) ∧
    (∀ (Q : Mat d d) (l : Fin d → ℝ), IsSpectralDecomp (sampleCov X) Q l →
      trace (sampleCov X) = ∑ k, l k) ∧
    ∀ Q ∈ orthogonalGroup (Fin d) ℝ,
      sampleCov (X * Q) = Qᵀ * sampleCov X * Q ∧ trace (sampleCov (X * Q)) = trace (sampleCov X)

/-- Replace `sorry` by your proof. -/
theorem pcaTrace : PcaTrace := by
  sorry

end Math3.Exercises.A1
