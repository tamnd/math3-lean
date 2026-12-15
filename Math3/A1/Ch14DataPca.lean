/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A1.Ch10Orthogonality
import Math3.A1.Ch11LeastSquares
import Math3.A1.Ch12Symmetric

/-!
# A1 Chapter 14: Data and principal component analysis

This module states and proves the results of Chapter 14 of the volume A1. A data matrix with `N`
samples and `d` features is `X : Mat N d`, and its row `X i : Vec d` is the sample `x_i`.

* `dataMean X` is the mean of the rows, and `dataCentred X` is the centred data `X - 1 mᵀ`. Its
  rows add up to `0`, and it is the product `(I - (1/N) 1 1ᵀ) X` with the centring matrix.
* `sampleCov X` is the sample covariance matrix `X_cᵀ X_c / (N - 1)`. It is positive
  semidefinite, `wᵀ S w` is the variance of the data along `w`, and its trace is the total
  variance.
* `IsPrincipalDirections X w l` says that `w 0, ..., w (d-1)` are orthonormal eigenvectors of `S`
  with the decreasing eigenvalues `l`. They always exist. The variance along a unit vector is
  largest along the principal directions. `pcaScores X w` is the matrix of the scores, and
  `pcaShare` and `pcaShareFirst` are the shares of the total variance.
* The SVD of the centred data gives the principal directions, the variances `σ_k² / (N - 1)` and
  the scores `U Σ`. Chapter 13 is not imported: the SVD is the hypothesis
  `X_c = U * pcaSigma N σ * Wᵀ` with orthogonal `U` and `W`.
* `pcaSpan w k`, the span of the first `k` principal directions, is the subspace of dimension `k`
  nearest to the centred points, with the distance `Metric.infDist` of
  `EuclideanSpace ℝ (Fin d)`. The proof uses the inequality of Ky Fan in place of the theorem of
  Eckart and Young. The best affine subspace with a given direction passes through the mean.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Matrix Finset
open scoped Pointwise

namespace Math3.A1

section DataPca

variable {N d : ℕ}

/-! ### The data matrix and centring -/

/-- The mean `m = (x_1 + ... + x_N) / N` of the rows of a data matrix `X`. -/
@[book "def:centred-data"]
noncomputable def dataMean (X : Mat N d) : Vec d :=
  fun j => (N : ℝ)⁻¹ * ∑ i, X i j

/-- Entry `j` of the mean is the `mean` (of Chapter 11) of column `j`. -/
theorem dataMean_apply (X : Mat N d) (j : Fin d) : dataMean X j = mean (X.col j) := by
  rw [dataMean, mean, div_eq_inv_mul]
  rfl

/-- Let `X` be an `N × d` data matrix with the rows `x_1ᵀ, ..., x_Nᵀ` and the mean `m`. The
centred data is the `N × d` matrix `X_c` whose row `i` is `(x_i - m)ᵀ`. In matrix form,
`X_c = X - 1 mᵀ`, where `1` is the vector in `ℝ^N` with all entries 1. -/
@[book "def:centred-data"]
noncomputable def dataCentred (X : Mat N d) : Mat N d :=
  X - vecMulVec 1 (dataMean X)

theorem dataCentred_apply (X : Mat N d) (i : Fin N) (j : Fin d) :
    dataCentred X i j = X i j - dataMean X j := by
  simp [dataCentred]

/-- Row `i` of the centred data is `x_i - m`. -/
theorem dataCentred_row (X : Mat N d) (i : Fin N) : dataCentred X i = X i - dataMean X := by
  ext j
  simp [dataCentred_apply]

/-- Each column of the centred data adds up to `0`. -/
theorem sum_dataCentred (X : Mat N d) (j : Fin d) : ∑ i, dataCentred X i j = 0 := by
  simp only [dataCentred_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, dataMean]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN' : (N : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, mul_inv_cancel₀ hN', one_mul, sub_self]

/-- The vectors `x_i - m` add up to `0`. -/
theorem sum_sub_dataMean (X : Mat N d) : ∑ i, (X i - dataMean X) = 0 := by
  funext j
  simpa only [Finset.sum_apply, Pi.sub_apply, Pi.zero_apply, dataCentred_apply] using
    sum_dataCentred X j

/-- Centring is the product with the centring matrix: `X_c = (I - (1/N) 1 1ᵀ) X`. -/
theorem dataCentred_eq_mul (X : Mat N d) :
    dataCentred X = (1 - (N : ℝ)⁻¹ • vecMulVec (1 : Vec N) (1 : Vec N) : Mat N N) * X := by
  ext i j
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
    dataCentred_apply, Matrix.mul_apply, dataMean, smul_eq_mul]
  simp [vecMulVec_apply]

/-- Centring twice gives the same result as centring once. -/
theorem dataCentred_dataCentred (X : Mat N d) : dataCentred (dataCentred X) = dataCentred X := by
  have h : dataMean (dataCentred X) = 0 := by
    funext j
    rw [dataMean, sum_dataCentred, mul_zero, Pi.zero_apply]
  rw [dataCentred, h]
  simp

/-! ### The covariance matrix -/

/-- Let `X` be an `N × d` data matrix with `N ≥ 2`, and let `X_c` be its centred data. The sample
covariance matrix of `X` is the `d × d` matrix `S = X_cᵀ X_c / (N - 1)`. Its entry `(j, k)` is
the covariance `s_jk`, and its diagonal entries are the variances `s_1², ..., s_d²`.

In Lean: the definition makes sense for every `N`; the results that need `N ≥ 2` assume it. -/
@[book "def:sample-covariance"]
noncomputable def sampleCov (X : Mat N d) : Mat d d :=
  ((N : ℝ) - 1)⁻¹ • ((dataCentred X)ᵀ * dataCentred X)

/-- Entry `(j, k)` of `S` is the covariance `s_jk = ∑ᵢ (x_ij - m_j)(x_ik - m_k) / (N - 1)`. -/
theorem sampleCov_apply (X : Mat N d) (j k : Fin d) :
    sampleCov X j k =
      (∑ i, (X i j - dataMean X j) * (X i k - dataMean X k)) / ((N : ℝ) - 1) := by
  simp [sampleCov, Matrix.mul_apply, dataCentred_apply, div_eq_inv_mul]

/-- The variance of the numbers `X_c w` is `wᵀ S w`: `‖X_c w‖² / (N - 1) = wᵀ S w`. -/
theorem dataVar_eq_dot_sampleCov (X : Mat N d) (w : Vec d) :
    (dataCentred X *ᵥ w) ⬝ᵥ (dataCentred X *ᵥ w) / ((N : ℝ) - 1) =
      w ⬝ᵥ (sampleCov X *ᵥ w) := by
  rw [sampleCov, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
    dotProduct_mulVec w (dataCentred X)ᵀ, vecMul_transpose, div_eq_inv_mul]

/-- The sample covariance matrix is symmetric. -/
theorem sampleCov_isSymm (X : Mat N d) : (sampleCov X).IsSymm :=
  (isSymm_transpose_mul_self _).smul _

/-- The sample covariance matrix `S` of an `N × d` data matrix is symmetric and positive
semidefinite. It is positive definite if and only if the columns of `X_c` are linearly
independent, and this needs `N ≥ d + 1`. -/
@[book "thm:covariance-psd"]
theorem covariance_psd (X : Mat N d) (hN : 2 ≤ N) :
    IsPosSemidef (sampleCov X) ∧
      (IsPosDef (sampleCov X) ↔ LinIndep ℝ (dataCentred X).col) ∧
      (LinIndep ℝ (dataCentred X).col → d + 1 ≤ N) := by
  have hN' : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hval : ∀ w, w ⬝ᵥ (sampleCov X *ᵥ w) =
      (dataCentred X *ᵥ w) ⬝ᵥ (dataCentred X *ᵥ w) / ((N : ℝ) - 1) :=
    fun w => (dataVar_eq_dot_sampleCov X w).symm
  refine ⟨⟨sampleCov_isSymm X, fun w => by
    rw [hval]; exact div_nonneg (dot_self_nonneg _) hN'.le⟩, ?_, ?_⟩
  · rw [(independence_test _).1]
    constructor
    · rintro ⟨-, h⟩
      rw [eq_bot_iff]
      intro w hw
      rw [mem_nullSpace_iff] at hw
      rw [Submodule.mem_bot]
      by_contra hw0
      have := h w hw0
      rw [hval, hw, dotProduct_zero, zero_div] at this
      exact lt_irrefl _ this
    · intro h
      refine ⟨sampleCov_isSymm X, fun w hw => ?_⟩
      rw [hval]
      have hXw : dataCentred X *ᵥ w ≠ 0 := fun h0 => hw (by
        have : w ∈ nullSpace (dataCentred X) := (mem_nullSpace_iff _ _).mpr h0
        rw [h] at this
        exact this)
      exact div_pos (lt_of_le_of_ne (dot_self_nonneg _)
        (fun h0 => hXw (dotProduct_self_eq_zero.mp h0.symm))) hN'
  · intro h
    let f : Vec N →ₗ[ℝ] ℝ :=
      { toFun := fun v => ∑ i, v i
        map_add' := fun u v => Finset.sum_add_distrib
        map_smul' := fun c v => by simp [Finset.mul_sum] }
    have hcol : ∀ j, (dataCentred X).col j ∈ LinearMap.ker f := fun j =>
      sum_dataCentred X j
    have hli : LinearIndependent ℝ
        (fun j => (⟨(dataCentred X).col j, hcol j⟩ : LinearMap.ker f)) :=
      LinearIndependent.of_comp (LinearMap.ker f).subtype ((linIndep_iff _).mp h)
    have h1 := hli.fintype_card_le_finrank
    have h2 := LinearMap.finrank_range_add_finrank_ker f
    have h3 : 0 < Module.finrank ℝ (LinearMap.range f) := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      exact ⟨⟨1, Pi.single ⟨0, by omega⟩ 1, by simp [f]⟩,
        fun h0 => one_ne_zero (congrArg Subtype.val h0)⟩
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at h1 h2
    omega

/-! ### Principal components -/

/-- The `d × d` matrix with the columns `w 0, ..., w (d-1)`. -/
def pcaMatrix (w : Fin d → Vec d) : Mat d d :=
  Matrix.of fun i k => w k i

theorem pcaMatrix_col (w : Fin d → Vec d) (k : Fin d) : (pcaMatrix w).col k = w k :=
  rfl

theorem pcaMatrix_col_eq (W : Mat d d) : pcaMatrix W.col = W :=
  rfl

/-- Orthonormal eigenvectors `w k` with the eigenvalues `l k` give the spectral decomposition
`A = W Λ Wᵀ` of Chapter 12. -/
theorem pca_isSpectralDecomp {A : Mat d d} {w : Fin d → Vec d} {l : Fin d → ℝ}
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) (hA : ∀ k, A *ᵥ w k = l k • w k) :
    IsSpectralDecomp A (pcaMatrix w) l :=
  isSpectralDecomp_of_eigen hw hA

/-- In the coordinates `y_j = w_j · v`, the quadratic form of `A` is `∑ λ_j y_j²`. -/
theorem pca_quad_eq {A : Mat d d} {w : Fin d → Vec d} {l : Fin d → ℝ}
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) (hA : ∀ k, A *ᵥ w k = l k • w k)
    (v : Vec d) : v ⬝ᵥ (A *ᵥ v) = ∑ j, l j * (w j ⬝ᵥ v) ^ 2 := by
  have h := principal_axes (pca_isSpectralDecomp hw hA) v
  rw [← (quadForm_eq A v).1, h.2]
  simp only [h.1, pcaMatrix_col]

/-- For an orthonormal basis `w`, `∑ (w_j · v)² = v · v`. -/
theorem pca_sum_sq {w : Fin d → Vec d} (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0)
    (v : Vec d) : ∑ j, (w j ⬝ᵥ v) ^ 2 = v ⬝ᵥ v := by
  have := pca_quad_eq (A := 1) (l := fun _ => 1) hw (fun k => by simp) v
  simpa using this.symm

/-- Let `S` be the covariance matrix of a data matrix, with the eigenvalues
`λ_1 ≥ λ_2 ≥ ... ≥ λ_d ≥ 0` and orthonormal eigenvectors `w_1, ..., w_d`. The variance of the
data along a unit vector `w` is `wᵀ S w`, and
1. its largest value over all unit vectors is `λ_1`, reached at `w = w_1`;
2. for `k = 2, ..., d`, its largest value over the unit vectors perpendicular to
   `w_1, ..., w_{k-1}` is `λ_k`, reached at `w = w_k`.

In Lean: the first part of the conjunction is the variance `‖X_c w‖² / (N - 1) = wᵀ S w`. The two
numbered parts are one statement for each index `k : Fin d`, counted from `0`; for `k = 0` the
side condition is empty. The eigenvalues are at least `0` by `covariance_psd`, so this is not a
hypothesis. -/
@[book "thm:pca-variance"]
theorem pca_variance {X : Mat N d} {w : Fin d → Vec d} {l : Fin d → ℝ}
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0)
    (hS : ∀ k, sampleCov X *ᵥ w k = l k • w k) (hl : Antitone l) :
    (∀ v : Vec d, (dataCentred X *ᵥ v) ⬝ᵥ (dataCentred X *ᵥ v) / ((N : ℝ) - 1) =
      v ⬝ᵥ (sampleCov X *ᵥ v)) ∧
    ∀ k : Fin d, (∀ v : Vec d, v ⬝ᵥ v = 1 → (∀ j < k, w j ⬝ᵥ v = 0) →
      v ⬝ᵥ (sampleCov X *ᵥ v) ≤ l k) ∧ w k ⬝ᵥ (sampleCov X *ᵥ w k) = l k := by
  refine ⟨dataVar_eq_dot_sampleCov X, fun k => ⟨fun v hv hperp => ?_, ?_⟩⟩
  · calc v ⬝ᵥ (sampleCov X *ᵥ v) = ∑ j, l j * (w j ⬝ᵥ v) ^ 2 := pca_quad_eq hw hS v
      _ ≤ ∑ j, l k * (w j ⬝ᵥ v) ^ 2 := Finset.sum_le_sum fun j _ => by
          rcases lt_or_ge j k with hjk | hjk
          · rw [hperp j hjk]
            simp
          · exact mul_le_mul_of_nonneg_right (hl hjk) (sq_nonneg _)
      _ = l k := by rw [← Finset.mul_sum, pca_sum_sq hw, hv, mul_one]
  · rw [hS, dotProduct_smul, hw, ite_eq_left rfl, smul_eq_mul, mul_one]

/-- Let `S` be the covariance matrix of a data matrix, with the eigenvalues
`λ_1 ≥ ... ≥ λ_d` and orthonormal eigenvectors `w_1, ..., w_d`. The vector `w_k` is the principal
direction number `k` of the data, and `λ_k` is the variance along it. -/
@[book "def:principal-direction"]
def IsPrincipalDirections (X : Mat N d) (w : Fin d → Vec d) (l : Fin d → ℝ) : Prop :=
  Antitone l ∧ (∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) ∧
    ∀ k, sampleCov X *ᵥ w k = l k • w k

/-- The principal directions are the columns of a spectral decomposition `S = W Λ Wᵀ` with
decreasing eigenvalues. -/
theorem isPrincipalDirections_iff (X : Mat N d) (w : Fin d → Vec d) (l : Fin d → ℝ) :
    IsPrincipalDirections X w l ↔
      Antitone l ∧ IsSpectralDecomp (sampleCov X) (pcaMatrix w) l :=
  ⟨fun h => ⟨h.1, pca_isSpectralDecomp h.2.1 h.2.2⟩,
    fun h => ⟨h.1, h.2.eigen.2, h.2.eigen.1⟩⟩

/-- Every data matrix has principal directions. -/
theorem exists_isPrincipalDirections (X : Mat N d) : ∃ w l, IsPrincipalDirections X w l := by
  have hS : (sampleCov X).IsHermitian := isHermitian_of_isSymm (sampleCov_isSymm X)
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  refine ⟨fun k => (hT.eigenvectorBasis hn k).ofLp, hT.eigenvalues hn,
    hT.eigenvalues_antitone hn, fun i j => ?_, fun k => ?_⟩
  · rw [← inner_eq_dotProduct]
    exact orthonormal_iff_ite.mp (hT.eigenvectorBasis hn).orthonormal i j
  · exact congrArg WithLp.ofLp (hT.apply_eigenvectorBasis hn k)

/-- Let `w_1, ..., w_d` be the principal directions of a data matrix `X` with the mean `m`. The
score of sample `i` on direction `k` is `z_ik = (x_i - m) · w_k`. The vector of the scores on
direction `k` is `z_k = X_c w_k`, and the matrix of all the scores is `Z = X_c W`.

In Lean: `pcaScores X w` is `Z = X_c W`, where `W = pcaMatrix w` has the columns `w k`. -/
@[book "def:principal-score"]
noncomputable def pcaScores (X : Mat N d) (w : Fin d → Vec d) : Mat N d :=
  dataCentred X * pcaMatrix w

/-- The score of sample `i` on direction `k` is `(x_i - m) · w_k`. -/
theorem pcaScores_apply (X : Mat N d) (w : Fin d → Vec d) (i : Fin N) (k : Fin d) :
    pcaScores X w i k = (X i - dataMean X) ⬝ᵥ w k := by
  simp [pcaScores, Matrix.mul_apply, dotProduct, pcaMatrix, dataCentred_apply]

/-- The vector of the scores on direction `k` is `X_c w_k`. -/
theorem pcaScores_col (X : Mat N d) (w : Fin d → Vec d) (k : Fin d) :
    (pcaScores X w).col k = dataCentred X *ᵥ w k := by
  ext i
  simp [pcaScores, Matrix.mul_apply, mulVec, dotProduct, pcaMatrix]

/-- The trace of a matrix `Q Λ Qᵀ` with `Q` orthogonal is the sum of the diagonal of `Λ`. -/
theorem pca_trace_eq_sum {A Q : Mat d d} {l : Fin d → ℝ} (h : IsSpectralDecomp A Q l) :
    trace A = ∑ k, l k := by
  obtain ⟨hQ, rfl⟩ := h
  rw [trace_mul_comm, ← Matrix.mul_assoc, (mem_orthogonalGroup_iff' _ _).mp hQ, Matrix.one_mul,
    trace_diagonal]

/-- The scores on two different directions have covariance `0`:
`Zᵀ Z / (N - 1) = Wᵀ S W = Λ`. -/
theorem pcaScores_cov {X : Mat N d} {w : Fin d → Vec d} {l : Fin d → ℝ}
    (h : IsPrincipalDirections X w l) :
    ((N : ℝ) - 1)⁻¹ • ((pcaScores X w)ᵀ * pcaScores X w) = diagonal l := by
  obtain ⟨hQ, hS⟩ := pca_isSpectralDecomp h.2.1 h.2.2
  have hQ' : (pcaMatrix w)ᵀ * pcaMatrix w = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ
  calc _ = (pcaMatrix w)ᵀ * sampleCov X * pcaMatrix w := by
        simp only [pcaScores, sampleCov, transpose_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc]
    _ = diagonal l := by
        rw [hS]
        simp only [Matrix.mul_assoc]
        rw [hQ', Matrix.mul_one, ← Matrix.mul_assoc, hQ', Matrix.one_mul]

/-- The total variance is the trace of `S`: `tr S = ∑ᵢ ‖x_i - m‖² / (N - 1)`. -/
theorem trace_sampleCov (X : Mat N d) :
    trace (sampleCov X) =
      (∑ i, dataCentred X i ⬝ᵥ dataCentred X i) / ((N : ℝ) - 1) := by
  rw [sampleCov, trace_smul, smul_eq_mul, div_eq_inv_mul]
  congr 1
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply, dotProduct]
  exact Finset.sum_comm

/-- The eigenvalues of `S` add up to the total variance `tr S`. -/
theorem trace_sampleCov_eq_sum {X : Mat N d} {w : Fin d → Vec d} {l : Fin d → ℝ}
    (h : IsPrincipalDirections X w l) : trace (sampleCov X) = ∑ k, l k :=
  pca_trace_eq_sum (pca_isSpectralDecomp h.2.1 h.2.2)

/-- Let `λ_1 ≥ ... ≥ λ_d` be the eigenvalues of the covariance matrix `S`, with `tr S > 0`. The
explained variance of direction `k` is `λ_k`, and its share of the total is
`λ_k / (λ_1 + ... + λ_d)`.

In Lean: `pcaShare l k` is the share of direction `k`, counted from `0`. -/
@[book "def:explained-variance"]
noncomputable def pcaShare (l : Fin d → ℝ) (k : Fin d) : ℝ :=
  l k / ∑ j, l j

/-- The first `k` directions explain the share `(λ_1 + ... + λ_k) / tr S`.

In Lean: `pcaShareFirst l k` divides by `λ_1 + ... + λ_d`, which is `tr S` by
`pcaShareFirst_eq`. -/
@[book "def:explained-variance"]
noncomputable def pcaShareFirst (l : Fin d → ℝ) (k : ℕ) : ℝ :=
  (∑ j : Fin d with j.val < k, l j) / ∑ j, l j

/-- For the variances along the principal directions, the share of the first `k` directions is
`(λ_1 + ... + λ_k) / tr S`. -/
theorem pcaShareFirst_eq {X : Mat N d} {w : Fin d → Vec d} {l : Fin d → ℝ}
    (h : IsPrincipalDirections X w l) (k : ℕ) :
    pcaShareFirst l k = (∑ j : Fin d with j.val < k, l j) / trace (sampleCov X) := by
  rw [pcaShareFirst, trace_sampleCov_eq_sum h]

/-! ### PCA by the SVD -/

/-- The `N × d` matrix `Σ` with `σ 0, σ 1, ...` on its main diagonal and `0` elsewhere. -/
def pcaSigma (N : ℕ) (σ : Fin d → ℝ) : Mat N d :=
  Matrix.of fun i k => if (i : ℕ) = k then σ k else 0

/-- `Σᵀ Σ` is the diagonal matrix of the `σ_k²`, when `σ_k = 0` for `k ≥ N`. -/
theorem pcaSigma_transpose_mul (σ : Fin d → ℝ) (hσ : ∀ k : Fin d, N ≤ (k : ℕ) → σ k = 0) :
    (pcaSigma N σ)ᵀ * pcaSigma N σ = diagonal fun k => σ k ^ 2 := by
  ext j k
  simp only [Matrix.mul_apply, transpose_apply, pcaSigma, of_apply, diagonal_apply]
  rcases lt_or_ge (j : ℕ) N with hj | hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · by_cases hjk : j = k
      · subst hjk
        simp [sq]
      · simp [hjk, Fin.val_ne_of_ne hjk]
    · intro i _ hi
      have : (i : ℕ) ≠ j := fun h => hi (Fin.ext h)
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero fun i _ => by
      rw [ite_eq_right (by have := i.isLt; omega), zero_mul]]
    split_ifs with hjk
    · simp [hσ j hj]
    · rfl

/-- Let `X_c` be the centred data of an `N × d` data matrix, with the singular value
decomposition `X_c = U Σ Wᵀ` and the singular values `σ_1 ≥ σ_2 ≥ ...`. Then:
1. the columns `w_1, ..., w_d` of `W` are principal directions of the data;
2. the variance along `w_k` is `λ_k = σ_k² / (N - 1)`, with `σ_k = 0` for `k > min(N, d)`;
3. the matrix of the scores is `Z = X_c W = U Σ`, so the scores on direction `k` are
   `z_k = σ_k u_k`.

In Lean: Chapter 13 is not imported, so the SVD is a hypothesis: `U` and `W` are orthogonal, and
`Σ = pcaSigma N σ` with `σ : Fin d → ℝ` decreasing, at least `0`, and `0` from the index `N` on.
The indices start at `0`, and the last part is stated for `k < N`, where `u_k` is a column of `U`;
for `k ≥ N` the column of `Z` is `0`. -/
@[book "thm:pca-svd"]
theorem pca_svd {X : Mat N d} (hN : 2 ≤ N) {U : Mat N N} {W : Mat d d} {σ : Fin d → ℝ}
    (hU : U ∈ orthogonalGroup (Fin N) ℝ) (hW : W ∈ orthogonalGroup (Fin d) ℝ)
    (hσ : Antitone σ) (hσ0 : ∀ k, 0 ≤ σ k) (hσN : ∀ k : Fin d, N ≤ (k : ℕ) → σ k = 0)
    (hX : dataCentred X = U * pcaSigma N σ * Wᵀ) :
    IsPrincipalDirections X W.col (fun k => σ k ^ 2 / ((N : ℝ) - 1)) ∧
      (∀ k, (dataCentred X *ᵥ W.col k) ⬝ᵥ (dataCentred X *ᵥ W.col k) / ((N : ℝ) - 1) =
        σ k ^ 2 / ((N : ℝ) - 1)) ∧
      pcaScores X W.col = U * pcaSigma N σ ∧
      ∀ (k : Fin d) (hk : (k : ℕ) < N), (pcaScores X W.col).col k = σ k • U.col ⟨k, hk⟩ := by
  have hU' : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' _ _).mp hU
  have hW' : Wᵀ * W = 1 := (mem_orthogonalGroup_iff' _ _).mp hW
  have hN' : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hS : IsSpectralDecomp (sampleCov X) W (fun k => σ k ^ 2 / ((N : ℝ) - 1)) := by
    refine ⟨hW, ?_⟩
    have hD : diagonal (fun k => σ k ^ 2 / ((N : ℝ) - 1)) =
        ((N : ℝ) - 1)⁻¹ • ((pcaSigma N σ)ᵀ * pcaSigma N σ) := by
      rw [pcaSigma_transpose_mul σ hσN]
      ext j k
      simp [diagonal_apply, div_eq_inv_mul]
    rw [hD, sampleCov, hX]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hU', Matrix.one_mul]
  have hZ : pcaScores X W.col = U * pcaSigma N σ := by
    rw [pcaScores, pcaMatrix_col_eq, hX, Matrix.mul_assoc, hW', Matrix.mul_one]
  have hl : Antitone fun k => σ k ^ 2 / ((N : ℝ) - 1) := fun i j hij =>
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (hσ0 j) (hσ hij) 2) hN'.le
  have heig := hS.eigen
  refine ⟨⟨hl, heig.2, heig.1⟩, fun k => ?_, hZ, fun k hk => ?_⟩
  · rw [dataVar_eq_dot_sampleCov, heig.1, dotProduct_smul, heig.2, ite_eq_left rfl, smul_eq_mul,
      mul_one]
  · rw [hZ]
    ext i
    simp only [col_apply, Matrix.mul_apply, pcaSigma, of_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp [mul_comm]
    · intro j _ hj
      rw [ite_eq_right (fun h => hj (Fin.ext h)), mul_zero]
    · simp

/-! ### The best subspace -/

/-- The span `V_k` of the first `k` principal directions `w 0, ..., w (k-1)`, as a subspace of
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def pcaSpan (w : Fin d → Vec d) (k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (Set.range fun i : {i : Fin d // (i : ℕ) < k} => toEuclidean (w i))

/-- The squared distance from `y` to the span `V` of orthonormal vectors `q_j` is
`‖y‖² - ∑ (q_j · y)²`. -/
theorem pca_infDist_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → Vec d}
    (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hV : Submodule.span ℝ (Set.range fun j => toEuclidean (q j)) = V) (y : Vec d) :
    Metric.infDist (toEuclidean y) V ^ 2 = y ⬝ᵥ y - ∑ j, (q j ⬝ᵥ y) ^ 2 := by
  subst hV
  set K := Submodule.span ℝ (Set.range fun j => toEuclidean (q j))
  set p : EuclideanSpace ℝ (Fin d) := ∑ j, (q j ⬝ᵥ y) • toEuclidean (q j) with hp
  have hpK : p ∈ K :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have horth : toEuclidean y - p ∈ Kᗮ := by
    rw [mem_orthogonal_span_range_iff]
    intro j
    rw [inner_sub_left, hp, sum_inner, Finset.sum_eq_single j]
    · rw [real_inner_smul_left, inner_toEuclidean, inner_toEuclidean, hq, ite_eq_left rfl, mul_one,
        dotProduct_comm, sub_self]
    · intro i _ hij
      rw [real_inner_smul_left, inner_toEuclidean, hq, ite_eq_right hij, mul_zero]
    · simp
  have hproj : K.starProjection (toEuclidean y) = p :=
    ((isOrthProjection_iff K _ _).mp ⟨hpK, horth⟩).symm
  have h0 : inner ℝ p (toEuclidean y - p) = 0 := Submodule.inner_right_of_mem_orthogonal hpK horth
  rw [← K.dist_starProjection_eq_infDist, hproj, dist_eq_norm, ← real_inner_self_eq_norm_sq,
    inner_sub_left, h0, sub_zero, inner_sub_right, inner_toEuclidean, hp, inner_sum]
  simp only [real_inner_smul_right, inner_toEuclidean]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [dotProduct_comm y (q j), sq]

/-- A weighted sum `∑ λ_i c_i` with decreasing `λ_i`, weights `0 ≤ c_i ≤ 1` and `∑ c_i = k` is
at most `λ_1 + ... + λ_k`. -/
theorem pca_sum_mul_le {l c : Fin d → ℝ} {k : ℕ} (hk : k ≤ d) (hl : Antitone l)
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hc : ∑ i, c i = k) :
    ∑ i, l i * c i ≤ ∑ i : Fin d with i.val < k, l i := by
  set e : Fin d → ℝ := fun i => if (i : ℕ) < k then 1 else 0 with he_def
  have he : ∑ i, e i = k := by
    simp [e, Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hk]
  have hrhs : ∑ i : Fin d with i.val < k, l i = ∑ i, l i * e i := by
    simp [e, Finset.sum_filter, mul_ite]
  rw [hrhs]
  obtain ⟨t, ht⟩ : ∃ t, ∀ i, t * (e i - c i) ≤ l i * (e i - c i) := by
    rcases lt_or_ge k d with hkd | hkd
    · refine ⟨l ⟨k, hkd⟩, fun i => ?_⟩
      by_cases hi : (i : ℕ) < k
      · simp only [e, ite_eq_left hi]
        exact mul_le_mul_of_nonneg_right (hl (Fin.le_iff_val_le_val.mpr (le_of_lt hi)))
          (by linarith [hc1 i])
      · simp only [e, ite_eq_right hi, zero_sub]
        exact mul_le_mul_of_nonpos_right (hl (Fin.le_iff_val_le_val.mpr (not_lt.mp hi)))
          (by linarith [hc0 i])
    · have hsum : ∑ i, (e i - c i) = 0 := by rw [Finset.sum_sub_distrib, he, hc, sub_self]
      have hnn : ∀ i ∈ Finset.univ, 0 ≤ e i - c i := fun i _ => by
        simp only [e, ite_eq_left (show (i : ℕ) < k by have := i.isLt; omega)]
        linarith [hc1 i]
      refine ⟨0, fun i => ?_⟩
      rw [(Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i)]
      simp
  have key : ∑ i, t * (e i - c i) ≤ ∑ i, l i * (e i - c i) := Finset.sum_le_sum fun i _ => ht i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, he, hc, sub_self, mul_zero] at key
  simp only [mul_sub, Finset.sum_sub_distrib] at key
  linarith

/-- The inequality of Ky Fan: for orthonormal vectors `q_1, ..., q_k` and a symmetric `A` with
the eigenvalues `λ_1 ≥ ... ≥ λ_d`, `∑ q_jᵀ A q_j ≤ λ_1 + ... + λ_k`. -/
theorem pca_kyFan {A : Mat d d} {w : Fin d → Vec d} {l : Fin d → ℝ}
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) (hA : ∀ k, A *ᵥ w k = l k • w k)
    (hl : Antitone l) {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → Vec d}
    (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) (hk : Fintype.card ι ≤ d) :
    ∑ j, q j ⬝ᵥ (A *ᵥ q j) ≤ ∑ i : Fin d with i.val < Fintype.card ι, l i := by
  have h1 : ∑ j, q j ⬝ᵥ (A *ᵥ q j) = ∑ i, l i * ∑ j, (w i ⬝ᵥ q j) ^ 2 := by
    simp only [pca_quad_eq hw hA, Finset.mul_sum]
    exact Finset.sum_comm
  rw [h1]
  refine pca_sum_mul_le hk hl (fun i => Finset.sum_nonneg fun j _ => sq_nonneg _)
    (fun i => ?_) ?_
  · have hon : Orthonormal ℝ fun j => toEuclidean (q j) :=
      orthonormal_iff_ite.mpr fun i j => by rw [inner_toEuclidean, hq]
    have := hon.sum_inner_products_le (toEuclidean (w i)) (s := Finset.univ)
    simp only [inner_toEuclidean, Real.norm_eq_abs, sq_abs] at this
    rw [← length_eq_norm, length_sq, hw, ite_eq_left rfl] at this
    simpa [dotProduct_comm] using this
  · rw [Finset.sum_comm]
    simp only [pca_sum_sq hw, hq]
    simp

/-- The sum of the squared distances from the centred points to the span `V` of orthonormal
vectors `q_j` is `(N - 1) (tr S - ∑ q_jᵀ S q_j)`. -/
theorem pca_sum_infDist_sq {X : Mat N d} (hN : 2 ≤ N) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → Vec d} (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hV : Submodule.span ℝ (Set.range fun j => toEuclidean (q j)) = V) :
    ∑ i, Metric.infDist (toEuclidean (dataCentred X i)) V ^ 2 =
      ((N : ℝ) - 1) * (trace (sampleCov X) - ∑ j, q j ⬝ᵥ (sampleCov X *ᵥ q j)) := by
  have hN' : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  simp only [pca_infDist_sq hq hV, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => (q j ⬝ᵥ dataCentred X i) ^ 2), trace_sampleCov, mul_sub,
    mul_div_cancel₀ _ hN', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← dataVar_eq_dot_sampleCov, mul_div_cancel₀ _ hN']
  simp only [dotProduct, mulVec, sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_comm (q j _)]

/-- Let `X_c` be the centred data of an `N × d` data matrix, with the principal directions
`w_1, ..., w_d` and the variances `λ_1 ≥ ... ≥ λ_d`. Let `1 ≤ k ≤ d`. Among all subspaces `V`
of `ℝ^d` of dimension `k`, the sum of the squared distances from the rows of `X_c` to `V` is
smallest for `V_k = span(w_1, ..., w_k)`. The smallest sum is
`(N - 1)(λ_{k+1} + ... + λ_d) = σ_{k+1}² + σ_{k+2}² + ...`.

In Lean: `ℝ^d` is `EuclideanSpace ℝ (Fin d)`, the distance is `Metric.infDist`, and `V_k` is
`pcaSpan w k`. The statement also holds for `k = 0`. The form with the singular values follows
from `σ_j² = (N - 1) λ_j` in `pca_svd`. -/
@[book "thm:best-subspace"]
theorem best_subspace {X : Mat N d} (hN : 2 ≤ N) {w : Fin d → Vec d} {l : Fin d → ℝ}
    (h : IsPrincipalDirections X w l) {k : ℕ} (hk : k ≤ d) :
    Module.finrank ℝ (pcaSpan w k) = k ∧
      ∑ i, Metric.infDist (toEuclidean (dataCentred X i)) (pcaSpan w k) ^ 2 =
        ((N : ℝ) - 1) * ∑ j : Fin d with k ≤ j.val, l j ∧
      ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ V = k →
        ((N : ℝ) - 1) * ∑ j : Fin d with k ≤ j.val, l j ≤
          ∑ i, Metric.infDist (toEuclidean (dataCentred X i)) V ^ 2 := by
  have htr := trace_sampleCov_eq_sum h
  obtain ⟨hl, hw, hS⟩ := h
  have hN' : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsplit :
      ∑ j, l j - ∑ j : Fin d with j.val < k, l j = ∑ j : Fin d with k ≤ j.val, l j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => (j : ℕ) < k)]
    simp [not_lt]
  let q : {i : Fin d // (i : ℕ) < k} → Vec d := fun i => w i
  have hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0 := fun i j => by
    simp only [q, hw, Subtype.ext_iff]
  have hcard : Fintype.card {i : Fin d // (i : ℕ) < k} = k := by
    rw [Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right hk]
  refine ⟨?_, ?_, fun V hV => ?_⟩
  · rw [pcaSpan, finrank_span_eq_card, hcard]
    exact (orthonormal_iff_ite.mpr fun i j => by
      rw [inner_toEuclidean]; exact hq i j).linearIndependent
  · rw [pca_sum_infDist_sq (X := X) hN hq (V := pcaSpan w k) rfl, htr, ← hsplit]
    congr 2
    have : ∀ j, q j ⬝ᵥ (sampleCov X *ᵥ q j) = l j := fun j => by
      change w j ⬝ᵥ (sampleCov X *ᵥ w j) = l j
      rw [hS, dotProduct_smul, hw, ite_eq_left rfl, smul_eq_mul, mul_one]
    simp only [this]
    exact (Finset.sum_subtype _ (fun j => by simp) l).symm
  · let b := stdOrthonormalBasis ℝ V
    let q' : Fin (Module.finrank ℝ V) → Vec d := fun j => ((b j : V) : EuclideanSpace ℝ (Fin d))
    have hq' : ∀ i j, q' i ⬝ᵥ q' j = if i = j then 1 else 0 := fun i j => by
      rw [← inner_eq_dotProduct]
      exact orthonormal_iff_ite.mp b.orthonormal i j
    have hspan : Submodule.span ℝ (Set.range fun j => toEuclidean (q' j)) = V := by
      have : (fun j => toEuclidean (q' j)) = V.subtype ∘ b := rfl
      rw [this, Set.range_comp, Submodule.span_image, ← b.coe_toBasis, b.toBasis.span_eq,
        Submodule.map_top, Submodule.range_subtype]
    have hkf := pca_kyFan hw hS hl hq' (by rw [Fintype.card_fin, hV]; exact hk)
    have hfilter : ∑ i : Fin d with i.val < Module.finrank ℝ V, l i =
        ∑ i : Fin d with i.val < k, l i := by
      rw [hV]
    rw [Fintype.card_fin, hfilter] at hkf
    rw [pca_sum_infDist_sq hN hq' hspan, htr, ← hsplit]
    exact mul_le_mul_of_nonneg_left (by linarith) hN'

/-- Let `V` be a subspace of `ℝ^d` and let `c` be a point. The sum of the squared distances from
`x_1, ..., x_N` to the affine subspace `c + V` is at least the sum of the squared distances to
`m + V`, with equality only when `m` lies in `c + V`.

In Lean: `ℝ^d` is `EuclideanSpace ℝ (Fin d)`, `c + V` is the set `c +ᵥ V`, and the distance is
`Metric.infDist`. The second part is an equivalence. -/
@[book "prop:pca-through-mean"]
theorem pca_through_mean (X : Mat N d) (hN : 0 < N) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) :
    ∑ i, Metric.infDist (toEuclidean (X i)) (toEuclidean (dataMean X) +ᵥ (V : Set _)) ^ 2 ≤
        ∑ i, Metric.infDist (toEuclidean (X i)) (c +ᵥ (V : Set _)) ^ 2 ∧
      (∑ i, Metric.infDist (toEuclidean (X i)) (c +ᵥ (V : Set _)) ^ 2 =
          ∑ i, Metric.infDist (toEuclidean (X i)) (toEuclidean (dataMean X) +ᵥ (V : Set _)) ^ 2 ↔
        toEuclidean (dataMean X) ∈ c +ᵥ (V : Set (EuclideanSpace ℝ (Fin d)))) := by
  set m := toEuclidean (dataMean X)
  let R := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - V.starProjection
  have hR : ∀ z, R z = z - V.starProjection z := fun z => rfl
  have hdist : ∀ a y, Metric.infDist y (a +ᵥ (V : Set (EuclideanSpace ℝ (Fin d)))) =
      ‖R (y - a)‖ := by
    intro a y
    have h := Metric.infDist_image (x := y - a) (t := (V : Set (EuclideanSpace ℝ (Fin d))))
      (isometry_vadd (EuclideanSpace ℝ (Fin d)) a)
    rw [Set.image_vadd, vadd_eq_add, add_sub_cancel] at h
    rw [h, ← V.dist_starProjection_eq_infDist, dist_eq_norm, hR]
  have hsum : ∑ i, (toEuclidean (X i) - m) = 0 := by
    have := congrArg toEuclidean (sum_sub_dataMean X)
    simpa [m, toEuclidean, WithLp.toLp_sum] using this
  have hsumR : ∑ i, R (toEuclidean (X i) - m) = 0 := by
    rw [← map_sum, hsum, map_zero]
  have key : ∑ i, Metric.infDist (toEuclidean (X i)) (c +ᵥ (V : Set _)) ^ 2 =
      ∑ i, Metric.infDist (toEuclidean (X i)) (m +ᵥ (V : Set _)) ^ 2 + N * ‖R (m - c)‖ ^ 2 := by
    simp only [hdist]
    have hsplit : ∀ i, R (toEuclidean (X i) - c) = R (toEuclidean (X i) - m) + R (m - c) :=
      fun i => by rw [← map_add, sub_add_sub_cancel]
    simp only [hsplit, norm_add_sq_real]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsumR,
      inner_zero_left, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  refine ⟨by rw [key]; exact le_add_of_nonneg_right (by positivity), ?_⟩
  rw [key, add_eq_left, mul_eq_zero, or_iff_right hN', pow_eq_zero_iff two_ne_zero, norm_eq_zero,
    hR, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff, Set.mem_vadd_set]
  constructor
  · intro h
    exact ⟨m - c, h, by simp [vadd_eq_add]⟩
  · rintro ⟨y, hy, hyc⟩
    rw [← hyc, vadd_eq_add, add_sub_cancel_left]
    exact hy

end DataPca

end Math3.A1
