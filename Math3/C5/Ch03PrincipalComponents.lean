/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Distributions.Gaussian.Real
import Math3.Core

/-!
# C5 Chapter 3: Principal Components and the Eckart-Young-Mirsky Theorem

The statements of Chapter 3 of C5 Data Analysis. A data matrix is a real matrix
`X : Matrix (Fin n) (Fin p) ℝ` with the rows `x_i = X i`. Its mean is `eymMeanBook X`, and the
centred data `X_c` is `eymCentredBook X`, with the rows `x_i - x̄`. The squared Euclidean norm
`‖v‖²` is the dot product `v ⬝ᵥ v`. The thin SVD is not built here: where a statement needs it,
the factors `U`, `Σ` and `V` are arguments, with the hypotheses `Uᵀ U = I` and `Vᵀ V = I`. A
unitarily invariant norm on the square matrices of order `ν` is a function with the norm axioms
that is unchanged by orthogonal factors on both sides (`EymUINormBook`). The double centring
uses the centring matrix `J = I - (1/n) 1 1ᵀ` (`eymCentringBook`).

These statements are not stated here: `cor:eym-ky-fan`, `cor:eym-nuclear`,
`thm:eym-frobenius-unique`, `thm:eym-direction-stability`, `thm:eym-mds-optimal` and
`thm:eym-ppca`. Of the partial statements, the inequality `‖A - B‖ ≥ ‖A - A_k‖` of
`thm:eym-mirsky-approximation`, the converse of `prop:eym-ui-gauge`, the identity `X_c V_k V_kᵀ =
A_k` of `prop:eym-reconstruction-error`, the cost claim of `prop:eym-gram-trick`, and the claims
on `rank B` and on the points `Q_r Λ_r^{1/2}` in `thm:eym-torgerson` are left out.
-/

namespace Math3.C5

open Matrix Finset
open scoped MatrixOrder

/-! ### Scores, loadings and reconstruction -/

/-- The mean `x̄` of the rows of a data matrix. -/
noncomputable def eymMeanBook {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Fin p → ℝ :=
  fun l => (∑ i, X i l) / n

/-- The centred data `X_c = X - 1 x̄ᵀ`. Its row `i` is `x_i - x̄`. -/
noncomputable def eymCentredBook {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i => X i - eymMeanBook X

/-- Loadings and scores: let `X_c = U Σ Vᵀ` be the thin SVD of the centred data. The column `v_j`
of `V` is the loading vector of component `j`, and its entry `v_{lj}` is the loading of variable
`l` on component `j`. The score of row `i` on component `j` is `z_{ij} = (x_i - x̄)ᵀ v_j`. The
scores on the first `k` components form the `n × k` matrix `X_c V_k = U_k Σ_k`. The
reconstruction of row `i` from `k` components is `x̂_i = x̄ + V_k V_kᵀ (x_i - x̄)`.

In Lean: the matrix `V_k` of the first `k` loadings is an argument `V`, and the SVD that gives it
is not built here. The scores are `X_c V_k`; the reconstruction is `eymReconBook`, and the
identity `X_c V_k = U_k Σ_k` is part of `eym_gram_trick_book`. -/
@[book "def:eym-scores"]
noncomputable def eymScoresBook {n p k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (V : Matrix (Fin p) (Fin k) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  eymCentredBook X * V

/-- The reconstruction `x̂_i = x̄ + V_k V_kᵀ (x_i - x̄)` of row `i` from the loadings `V_k`. -/
noncomputable def eymReconBook {n p k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (V : Matrix (Fin p) (Fin k) ℝ) (i : Fin n) : Fin p → ℝ :=
  eymMeanBook X + V *ᵥ (Vᵀ *ᵥ (X i - eymMeanBook X))

/-- The score of row `i` on component `j` is `(x_i - x̄)ᵀ v_j`. -/
theorem eymScoresBook_apply {n p k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (V : Matrix (Fin p) (Fin k) ℝ) (i : Fin n) (j : Fin k) :
    eymScoresBook X V i j = (X i - eymMeanBook X) ⬝ᵥ fun l => V l j := by
  simp [eymScoresBook, eymCentredBook, Matrix.mul_apply, dotProduct]

/-- The Gram matrix `X_cᵀ X_c` of the centred data is symmetric. -/
theorem eym_gram_isHermitian {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    ((eymCentredBook X)ᵀ * eymCentredBook X).IsHermitian := by
  simpa using (posSemidef_conjTranspose_mul_self (eymCentredBook X)).isHermitian

/-- The sum of the squared norms of the rows of `M` is `tr (Mᵀ M)`. -/
theorem eym_sum_dot_rows {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    ∑ i, M i ⬝ᵥ M i = (Mᵀ * M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
  exact Finset.sum_comm

/-- Error of the reconstruction: let `1 ≤ k < r`, and let `A_k` be the truncated SVD of rank `k`
of `A = X_c`. Then `X_c V_k V_kᵀ = A_k`, and
`∑_{i=1}^n ‖x_i - x̂_i‖² = ‖X_c - A_k‖_F² = ∑_{j > k} σ_j² = (n - 1) ∑_{j > k} λ_j`.

In Lean: let the columns of `V` be orthonormal eigenvectors of `X_cᵀ X_c`, with the eigenvalues
`d_1, …, d_k`. Then the error of the reconstruction is the sum of all the eigenvalues of `X_cᵀ X_c`
minus `d_1 + ⋯ + d_k`. The eigenvalues of `X_cᵀ X_c` are `σ_1², …, σ_r²` and zeros, so for
`V = V_k`, with `d_j = σ_j²`, this is `∑_{j > k} σ_j²`.

Partial: The identity `X_c V_k V_kᵀ = A_k` with the truncated SVD, and the form
`(n - 1) ∑_{j > k} λ_j` of the error, are left out. -/
@[book "prop:eym-reconstruction-error"]
theorem eym_reconstruction_error_book {n p k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (V : Matrix (Fin p) (Fin k) ℝ) (hV : Vᵀ * V = 1) (d : Fin k → ℝ)
    (hd : (eymCentredBook X)ᵀ * eymCentredBook X * V = V * diagonal d) :
    ∑ i, (X i - eymReconBook X V i) ⬝ᵥ (X i - eymReconBook X V i) =
      ∑ j, (eym_gram_isHermitian X).eigenvalues j - ∑ j, d j := by
  set C := eymCentredBook X with hCdef
  have hC : ∀ i, C i = X i - eymMeanBook X := fun i => rfl
  have hrow : ∀ i, X i - eymReconBook X V i = C i - V *ᵥ (Vᵀ *ᵥ C i) := by
    intro i
    rw [eymReconBook, sub_add_eq_sub_sub, hC]
  have hpy : ∀ w : Fin p → ℝ, (w - V *ᵥ (Vᵀ *ᵥ w)) ⬝ᵥ (w - V *ᵥ (Vᵀ *ᵥ w)) =
      w ⬝ᵥ w - (Vᵀ *ᵥ w) ⬝ᵥ (Vᵀ *ᵥ w) := by
    intro w
    have h1 : w ⬝ᵥ (V *ᵥ (Vᵀ *ᵥ w)) = (Vᵀ *ᵥ w) ⬝ᵥ (Vᵀ *ᵥ w) := by
      rw [dotProduct_mulVec, mulVec_transpose]
    have h2 : (V *ᵥ (Vᵀ *ᵥ w)) ⬝ᵥ (V *ᵥ (Vᵀ *ᵥ w)) = (Vᵀ *ᵥ w) ⬝ᵥ (Vᵀ *ᵥ w) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hV, one_mulVec]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, dotProduct_comm (V *ᵥ _) w, h1, h2]
    ring
  have hCV : ∀ i, Vᵀ *ᵥ C i = (C * V) i := by
    intro i
    funext j
    simp [mulVec, dotProduct, Matrix.mul_apply, mul_comm]
  have h1 : (C * V)ᵀ * (C * V) = diagonal d := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Cᵀ, hd, ← Matrix.mul_assoc, hV,
      Matrix.one_mul]
  calc ∑ i, (X i - eymReconBook X V i) ⬝ᵥ (X i - eymReconBook X V i)
      = ∑ i, (C i ⬝ᵥ C i - (C * V) i ⬝ᵥ (C * V) i) :=
        Finset.sum_congr rfl fun i _ => by rw [hrow, hpy, hCV]
    _ = (Cᵀ * C).trace - ((C * V)ᵀ * (C * V)).trace := by
        rw [Finset.sum_sub_distrib, eym_sum_dot_rows, eym_sum_dot_rows]
    _ = ∑ j, (eym_gram_isHermitian X).eigenvalues j - ∑ j, d j := by
        rw [h1, trace_diagonal, (eym_gram_isHermitian X).trace_eq_sum_eigenvalues]
        simp

/-- A matrix times the column `j` of `N` is the column `j` of `M N`. -/
theorem eym_mulVec_col {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (j : Fin k) : (M *ᵥ fun i => N i j) = fun i => (M * N) i j := by
  funext i
  simp [mulVec, dotProduct, Matrix.mul_apply]

/-- The Gram matrix of the centred rows: let `G = X_c X_cᵀ`. Then `G = U Σ² Uᵀ`, so the nonzero
eigenvalues of `G` are `σ_1², …, σ_r²`, with the eigenvectors `u_1, …, u_r`. For `j ≤ r` the
loadings and scores are `v_j = (1/σ_j) X_cᵀ u_j` and `X_c v_j = σ_j u_j`. Forming `G` and its
eigenvalues costs `O(n² p + n³)` operations, against `O(n p² + p³)` for `S`.

In Lean: for any `A = U Σ Vᵀ` with `Uᵀ U = I` and `Vᵀ V = I`, the identity `G = U Σ² Uᵀ`,
`G u_j = σ_j² u_j`, the score matrix `A V = U Σ`, and the two formulas for each `j` with `σ_j ≠ 0`.

Partial: That `σ_1², …, σ_r²` are all the nonzero eigenvalues of `G`, and the count of the
operations, are left out. -/
@[book "prop:eym-gram-trick"]
theorem eym_gram_trick_book {n p r : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin r) ℝ) (σ : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hA : A = U * diagonal σ * Vᵀ) :
    A * Aᵀ = U * diagonal (fun j => σ j ^ 2) * Uᵀ ∧
      (∀ j, (A * Aᵀ) *ᵥ (fun i => U i j) = σ j ^ 2 • fun i => U i j) ∧
      A * V = U * diagonal σ ∧
      ∀ j, σ j ≠ 0 → ((fun l => V l j) = (σ j)⁻¹ • (Aᵀ *ᵥ fun i => U i j) ∧
        (A *ᵥ fun l => V l j) = σ j • fun i => U i j) := by
  have hAt : Aᵀ = V * diagonal σ * Uᵀ := by
    rw [hA, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
      ← Matrix.mul_assoc]
  have hAV : A * V = U * diagonal σ := by rw [hA, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hAtU : Aᵀ * U = V * diagonal σ := by rw [hAt, Matrix.mul_assoc, hU, Matrix.mul_one]
  have hsq : (fun j => σ j * σ j) = fun j => σ j ^ 2 := funext fun j => (sq (σ j)).symm
  have hG : A * Aᵀ = U * diagonal (fun j => σ j ^ 2) * Uᵀ := by
    rw [hAt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAV, Matrix.mul_assoc U,
      diagonal_mul_diagonal, hsq]
  have hGU : A * Aᵀ * U = U * diagonal (fun j => σ j ^ 2) := by
    rw [hG, Matrix.mul_assoc, hU, Matrix.mul_one]
  refine ⟨hG, fun j => ?_, hAV, fun j hj => ⟨?_, ?_⟩⟩
  · rw [eym_mulVec_col, hGU]
    funext i
    simp [mul_diagonal, mul_comm]
  · rw [eym_mulVec_col, hAtU]
    funext l
    simp [mul_diagonal]
    field_simp
  · rw [eym_mulVec_col, hAV]
    funext i
    simp [mul_diagonal, mul_comm]

/-! ### Choosing the number of components -/

/-- The sample covariance matrix `S = X_cᵀ X_c / (n - 1)`. -/
noncomputable def eymCovBook {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ((n : ℝ) - 1)⁻¹ • ((eymCentredBook X)ᵀ * eymCentredBook X)

/-- The sample covariance matrix is symmetric. -/
theorem eym_cov_isHermitian {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    (eymCovBook X).IsHermitian := by
  unfold IsHermitian eymCovBook
  rw [conjTranspose_smul, (eym_gram_isHermitian X).eq, star_trivial]

/-- Scree plot: the scree plot of a data matrix is the plot of the variances `λ_j` of its
principal components against `j = 1, 2, …`.

In Lean: the set of the points `(j, λ_j)` of the plot, where `λ_1 ≥ λ_2 ≥ ⋯` are the eigenvalues
of the sample covariance matrix `S` in decreasing order (`Matrix.IsHermitian.eigenvalues₀`). -/
@[book "def:eym-scree"]
noncomputable def eymScreeBook {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Set (ℝ × ℝ) :=
  Set.range fun j : Fin (Fintype.card (Fin p)) =>
    (((j : ℕ) : ℝ) + 1, (eym_cov_isHermitian X).eigenvalues₀ j)

/-- The variances on the scree plot decrease. -/
theorem eymScreeBook_antitone {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Antitone (eym_cov_isHermitian X).eigenvalues₀ :=
  (eym_cov_isHermitian X).eigenvalues₀_antitone

/-! ### Symmetric gauge functions -/

/-- Symmetric gauge function: a function `Φ : ℝ^ν → ℝ` is a symmetric gauge function if it is a
norm and `Φ(Px) = Φ(x)` and `Φ(Dx) = Φ(x)` for all `x`, every permutation matrix `P` and every
diagonal matrix `D` with diagonal entries `±1`.

In Lean: the norm axioms are `Φ(x) = 0 → x = 0`, `Φ(c x) = |c| Φ(x)` and the triangle
inequality. The vector `Px` is `x ∘ σ` for a permutation `σ`. -/
@[book "def:eym-symmetric-gauge"]
def EymSymmetricGaugeBook {ν : ℕ} (Φ : (Fin ν → ℝ) → ℝ) : Prop :=
  (∀ x, Φ x = 0 → x = 0) ∧ (∀ (c : ℝ) x, Φ (c • x) = |c| * Φ x) ∧
    (∀ x y, Φ (x + y) ≤ Φ x + Φ y) ∧ (∀ (σ : Equiv.Perm (Fin ν)) x, Φ (x ∘ σ) = Φ x) ∧
    ∀ d : Fin ν → ℝ, (∀ i, d i = 1 ∨ d i = -1) → ∀ x, Φ (diagonal d *ᵥ x) = Φ x

/-- A unitarily invariant norm on the real square matrices of order `ν`: a norm `N` with
`N(Q A Z) = N(A)` for all orthogonal `Q` and `Z`. -/
def EymUINormBook {ν : ℕ} (N : Matrix (Fin ν) (Fin ν) ℝ → ℝ) : Prop :=
  (∀ A, N A = 0 → A = 0) ∧ (∀ (c : ℝ) A, N (c • A) = |c| * N A) ∧
    (∀ A B, N (A + B) ≤ N A + N B) ∧
    ∀ Q Z A, Qᵀ * Q = 1 → Zᵀ * Z = 1 → N (Q * A * Z) = N A

/-- Von Neumann: let `‖·‖` be a unitarily invariant norm on the real `m × n` matrices. Then
`Φ(x) = ‖diag(x)‖` is a symmetric gauge function, and `‖A‖ = Φ(σ(A))` for every `A`.
Conversely, for every symmetric gauge function `Φ` on `ℝ^ν`, the function `A ↦ Φ(σ(A))` is a
unitarily invariant norm.

In Lean: for square matrices, `m = n = ν`. The first claim, and `‖A‖ = Φ(s)` for every
`A = Q diag(s) Z` with orthogonal `Q` and `Z`, such as a full SVD with `s = σ(A)`.

Partial: The converse, that each symmetric gauge function gives a unitarily invariant norm, and the
case of matrices that are not square, are left out. -/
theorem eym_ui_gauge_book {ν : ℕ} {N : Matrix (Fin ν) (Fin ν) ℝ → ℝ} (hN : EymUINormBook N) :
    EymSymmetricGaugeBook (fun x => N (diagonal x)) ∧
      ∀ Q Z : Matrix (Fin ν) (Fin ν) ℝ, ∀ s : Fin ν → ℝ, Qᵀ * Q = 1 → Zᵀ * Z = 1 →
        N (Q * diagonal s * Z) = N (diagonal s) := by
  obtain ⟨h0, hsm, htri, hinv⟩ := hN
  refine ⟨⟨fun x hx => diagonal_eq_zero.mp (h0 _ hx), fun c x => ?_, fun x y => ?_,
    fun σ x => ?_, fun d hd x => ?_⟩, fun Q Z s hQ hZ => hinv Q Z _ hQ hZ⟩
  · change N (diagonal (c • x)) = |c| * N (diagonal x)
    rw [diagonal_smul, hsm]
  · change N (diagonal (x + y)) ≤ N (diagonal x) + N (diagonal y)
    have h : diagonal (x + y) = diagonal x + diagonal y := (diagonal_add x y).symm
    rw [h]
    exact htri _ _
  · set P : Matrix (Fin ν) (Fin ν) ℝ := (1 : Matrix (Fin ν) (Fin ν) ℝ).submatrix σ id with hPdef
    have hP : P * diagonal x * Pᵀ = diagonal (x ∘ σ) := by
      rw [← submatrix_diagonal_equiv x σ]
      ext i j
      simp [P, Matrix.mul_apply, Matrix.one_apply]
    have hPt : Pᵀ = (1 : Matrix (Fin ν) (Fin ν) ℝ).submatrix id σ := by
      rw [hPdef, transpose_submatrix, transpose_one]
    have hP1 : Pᵀ * P = 1 := by
      rw [hPt, hPdef, submatrix_mul_equiv 1 1 id σ id, Matrix.mul_one, submatrix_id_id]
    have hP2 : Pᵀᵀ * Pᵀ = 1 := by
      rw [transpose_transpose]
      exact mul_eq_one_comm.mp hP1
    change N (diagonal (x ∘ σ)) = N (diagonal x)
    rw [← hP, hinv P Pᵀ _ hP1 hP2]
  · have hdd : (fun i => d i * d i) = fun _ => (1 : ℝ) := by
      funext i
      rcases hd i with h | h <;> rw [h] <;> norm_num
    have hD : (diagonal d)ᵀ * diagonal d = 1 := by
      rw [diagonal_transpose, diagonal_mul_diagonal, hdd, diagonal_one]
    have h : diagonal (diagonal d *ᵥ x) = diagonal d * diagonal x * 1 := by
      rw [Matrix.mul_one, diagonal_mul_diagonal]
      congr 1
      funext i
      rw [mulVec_diagonal]
    change N (diagonal (diagonal d *ᵥ x)) = N (diagonal x)
    rw [h, hinv _ _ _ hD (by simp)]

/-- One step of the proof of `prop:eym-gauge-monotone`: lowering one entry in absolute value does
not raise a symmetric gauge function. -/
theorem eym_gauge_step {ν : ℕ} {Φ : (Fin ν → ℝ) → ℝ} (hΦ : EymSymmetricGaugeBook Φ)
    (w : Fin ν → ℝ) (i : Fin ν) (a : ℝ) (ha : |a| ≤ |w i|) :
    Φ (Function.update w i a) ≤ Φ w := by
  obtain ⟨-, hsm, htri, -, hsign⟩ := hΦ
  by_cases hb : w i = 0
  · have ha0 : |a| ≤ 0 := by rwa [hb, abs_zero] at ha
    have hw : Function.update w i a = w := by
      rw [abs_nonpos_iff.mp ha0, ← hb, Function.update_eq_self]
    exact (congrArg Φ hw).le
  · obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 + a / w i) / 2 := ⟨_, rfl⟩
    have hq : |a / w i| ≤ 1 := by
      rw [abs_div]
      exact div_le_one_of_le₀ ha (abs_nonneg _)
    have ht0 : 0 ≤ t := by
      rw [ht]
      linarith [(abs_le.mp hq).1]
    have ht1 : 0 ≤ 1 - t := by
      rw [ht]
      linarith [(abs_le.mp hq).2]
    obtain ⟨d, hd_def⟩ : ∃ d : Fin ν → ℝ, d = Function.update (1 : Fin ν → ℝ) i (-1) := ⟨_, rfl⟩
    have hd : ∀ k, d k = 1 ∨ d k = -1 := by
      intro k
      by_cases hk : k = i
      · right
        rw [hd_def, hk, Function.update_self]
      · left
        rw [hd_def, Function.update_of_ne hk, Pi.one_apply]
    have heq : Function.update w i a = t • w + (1 - t) • (diagonal d *ᵥ w) := by
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, hd_def]
      by_cases hk : k = i
      · rw [hk, Function.update_self, Function.update_self, ht]
        field_simp
        ring
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, Pi.one_apply]
        ring
    calc Φ (Function.update w i a) = Φ (t • w + (1 - t) • (diagonal d *ᵥ w)) := by rw [heq]
      _ ≤ Φ (t • w) + Φ ((1 - t) • (diagonal d *ᵥ w)) := htri _ _
      _ = t * Φ w + (1 - t) * Φ w := by
        rw [hsm, hsm, hsign d hd, abs_of_nonneg ht0, abs_of_nonneg ht1]
      _ = Φ w := by ring

/-- Monotone gauge: let `Φ` be a symmetric gauge function on `ℝ^ν`. If `|x_i| ≤ |y_i|` for
`i = 1, …, ν`, then `Φ(x) ≤ Φ(y)`. -/
@[book "prop:eym-gauge-monotone"]
theorem eym_gauge_monotone_book {ν : ℕ} {Φ : (Fin ν → ℝ) → ℝ} (hΦ : EymSymmetricGaugeBook Φ)
    (x y : Fin ν → ℝ) (h : ∀ i, |x i| ≤ |y i|) : Φ x ≤ Φ y := by
  have key : ∀ s : Finset (Fin ν), ∀ x y : Fin ν → ℝ, (∀ i, |x i| ≤ |y i|) →
      (∀ i ∉ s, x i = y i) → Φ x ≤ Φ y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x y _ hs
      have hxy : x = y := funext fun i => hs i (by simp)
      exact (congrArg Φ hxy).le
    | insert i s hi ih =>
      intro x y hxy hs
      have h1 : Φ (Function.update x i (y i)) ≤ Φ y := by
        refine ih _ _ (fun k => ?_) (fun k hk => ?_)
        · by_cases hki : k = i
          · simp [hki]
          · rw [Function.update_of_ne hki]
            exact hxy k
        · by_cases hki : k = i
          · simp [hki]
          · rw [Function.update_of_ne hki]
            exact hs k (by simp [hki, hk])
      have h2 : Φ x ≤ Φ (Function.update x i (y i)) := by
        have := eym_gauge_step hΦ (Function.update x i (y i)) i (x i)
          (by rw [Function.update_self]; exact hxy i)
        rwa [Function.update_idem, Function.update_eq_self] at this
      exact h2.trans h1
  exact key Finset.univ x y h fun i hi => absurd (Finset.mem_univ i) hi

/-! ### The milestone -/

/-- The Eckart-Young-Mirsky theorem: let `A` be a real `m × n` matrix and `0 ≤ k < ν`. For every
unitarily invariant norm with the gauge function `Φ` and every `m × n` matrix `B` with
`rank B ≤ k`, `‖A - B‖ ≥ ‖A - A_k‖ = Φ(σ_{k+1}, …, σ_ν, 0, …, 0)`.

In Lean: the equality, for square matrices. For `A = Q diag(s) Z` with orthogonal `Q` and `Z` and
its truncation `A_k = Q diag(s_1, …, s_k, 0, …, 0) Z`, the norm `‖A - A_k‖` is
`Φ(0, …, 0, s_{k+1}, …, s_ν)`, which is `Φ(s_{k+1}, …, s_ν, 0, …, 0)` by the permutation invariance
of `Φ` (`eym_ui_gauge_book`).

Partial: The inequality `‖A - B‖ ≥ ‖A - A_k‖` for each `B` of rank at most `k`, and the case of
matrices that are not square, are left out. -/
theorem eym_mirsky_approximation_book {ν : ℕ} {N : Matrix (Fin ν) (Fin ν) ℝ → ℝ}
    (hN : EymUINormBook N) (Q Z : Matrix (Fin ν) (Fin ν) ℝ) (hQ : Qᵀ * Q = 1) (hZ : Zᵀ * Z = 1)
    (s : Fin ν → ℝ) (k : ℕ) :
    N (Q * diagonal s * Z - Q * diagonal (fun i : Fin ν => if (i : ℕ) < k then s i else 0) * Z) =
      N (diagonal fun i : Fin ν => if (i : ℕ) < k then 0 else s i) := by
  have h : diagonal s - diagonal (fun i : Fin ν => if (i : ℕ) < k then s i else 0) =
      diagonal fun i : Fin ν => if (i : ℕ) < k then 0 else s i := by
    rw [diagonal_sub]
    congr 1
    funext i
    split_ifs <;> ring
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, h, hN.2.2.2 Q Z _ hQ hZ]

/-! ### Classical multidimensional scaling -/

/-- The centring matrix `J = I - (1/n) 1 1ᵀ`. -/
noncomputable def eymCentringBook (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (n : ℝ)⁻¹ • Matrix.of fun _ _ => 1

/-- Double centring: the double centring of a symmetric `n × n` matrix `D` is the matrix
`B = -(1/2) J D J`.

In Lean: the symmetry of `D` is left to the statements that use it. -/
@[book "def:eym-double-centring"]
noncomputable def eymDoubleCentreBook {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  -(1 / 2 : ℝ) • (eymCentringBook n * D * eymCentringBook n)

theorem eymCentring_mul_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (eymCentringBook n * M) i j = M i j - (n : ℝ)⁻¹ * ∑ k, M k j := by
  rw [eymCentringBook, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul]
  simp [Matrix.mul_apply]

theorem mul_eymCentring_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (M * eymCentringBook n) i j = M i j - (n : ℝ)⁻¹ * ∑ l, M i l := by
  rw [eymCentringBook, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul]
  simp [Matrix.mul_apply]

theorem eymCentring_transpose (n : ℕ) : (eymCentringBook n)ᵀ = eymCentringBook n := by
  ext i j
  by_cases h : i = j
  · rw [h]
    rfl
  · simp [eymCentringBook, h, Ne.symm h]

/-- The entries of `J M J`. -/
theorem eym_JMJ_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (eymCentringBook n * M * eymCentringBook n) i j = M i j - (n : ℝ)⁻¹ * ∑ k, M k j -
      (n : ℝ)⁻¹ * ∑ l, M i l + (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ l, ∑ k, M k l := by
  simp only [mul_eymCentring_apply, eymCentring_mul_apply, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

/-- If `D` is symmetric with zero diagonal and `B = -(1/2) J D J`, then
`d_{ij} = b_{ii} + b_{jj} - 2 b_{ij}`. -/
theorem eym_double_centre_key {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hD : Dᵀ = D)
    (h0 : ∀ i, D i i = 0) (i j : Fin n) :
    D i j = eymDoubleCentreBook D i i + eymDoubleCentreBook D j j -
      2 * eymDoubleCentreBook D i j := by
  have hc : ∀ j, ∑ k, D k j = ∑ l, D j l := fun j =>
    Finset.sum_congr rfl fun k _ => congrFun (congrFun hD j) k
  simp only [eymDoubleCentreBook, Matrix.smul_apply, smul_eq_mul, eym_JMJ_apply, hc, h0]
  ring

/-- The double centring of a symmetric matrix is symmetric. -/
theorem eym_double_centre_isHermitian {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hD : Dᵀ = D) :
    (eymDoubleCentreBook D).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial, eymDoubleCentreBook, transpose_smul, transpose_mul,
    transpose_mul, eymCentring_transpose, hD, Matrix.mul_assoc]

/-- The matrix `D` is a Euclidean distance matrix: there are points `y_1, …, y_n` in some `ℝ^k`
with `d_{ij} = ‖y_i - y_j‖²`. The points are the rows of `Y`. -/
def EymEdmBook {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ k : ℕ, ∃ Y : Matrix (Fin n) (Fin k) ℝ, ∀ i j, D i j = ∑ l, (Y i l - Y j l) ^ 2

/-- Torgerson and Schoenberg: let `D` be a symmetric `n × n` matrix with zero diagonal, and
`B = -(1/2) J D J`. Then `D` is a Euclidean distance matrix if and only if `B` is positive
semidefinite. In that case the least `k` for which points in `ℝ^k` exist is `rank B`. Points are
the rows of `Y = Q_r Λ_r^{1/2}`, where `B = Q Λ Qᵀ` with the eigenvalues in decreasing order and
`r = rank B`.

In Lean: the equivalence.

Partial: That the least dimension `k` is the rank of `B`, and that the rows of `Q_r Λ_r^{1/2}` are
such points, are left out. -/
@[book "thm:eym-torgerson"]
theorem eym_torgerson_book {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hD : Dᵀ = D)
    (h0 : ∀ i, D i i = 0) : EymEdmBook D ↔ (eymDoubleCentreBook D).PosSemidef := by
  constructor
  · rintro ⟨k, Y, hY⟩
    set J := eymCentringBook n with hJ
    set G := Y * Yᵀ with hG
    set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i _ => G i i with hA
    have hDA : D = A + Aᵀ - (2 : ℝ) • G := by
      ext i j
      rw [hY i j]
      simp only [hA, hG, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hAJ : A * J = 0 := by
      ext i j
      have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
      rw [hJ, mul_eymCentring_apply, Matrix.zero_apply]
      simp only [hA, Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [inv_mul_cancel_left₀ hn, sub_self]
    have hJA : J * Aᵀ = 0 := by
      ext i j
      have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
      rw [hJ, eymCentring_mul_apply, Matrix.zero_apply]
      simp only [hA, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [inv_mul_cancel_left₀ hn, sub_self]
    have hB : eymDoubleCentreBook D = (J * Y) * (J * Y)ᵀ := by
      calc eymDoubleCentreBook D = -(1 / 2 : ℝ) • (J * (A + Aᵀ - (2 : ℝ) • G) * J) := by
            rw [eymDoubleCentreBook, ← hJ, ← hDA]
        _ = -(1 / 2 : ℝ) • (J * (A * J) + J * Aᵀ * J - (2 : ℝ) • (J * G * J)) := by
            simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
              Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = J * G * J := by
            rw [hAJ, hJA, Matrix.mul_zero, Matrix.zero_mul, zero_add, zero_sub, smul_neg,
              smul_smul, neg_mul, neg_smul, neg_neg]
            norm_num
        _ = (J * Y) * (J * Y)ᵀ := by
            rw [transpose_mul, hJ, eymCentring_transpose, hG]
            simp only [Matrix.mul_assoc]
    have hps := posSemidef_self_mul_conjTranspose (J * Y)
    rw [conjTranspose_eq_transpose_of_trivial] at hps
    rw [hB]
    exact hps
  · intro hB
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hB.nonneg
    refine ⟨n, R, fun i j => ?_⟩
    rw [eym_double_centre_key D hD h0 i j, hR]
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring

/-- Classical multidimensional scaling: let `D` be a symmetric `n × n` matrix with zero diagonal
and `B = -(1/2) J D J = Q Λ Qᵀ`, with `λ_1 ≥ ⋯ ≥ λ_n` and `λ_k > 0`. Classical
multidimensional scaling in dimension `k` places object `i` at row `i` of
`Y_k = Q_k Λ_k^{1/2} ∈ ℝ^{n × k}`.

In Lean: `Q` is the matrix of eigenvectors `Matrix.IsHermitian.eigenvectorUnitary` of `B`, and
its columns are taken in the decreasing order of `Matrix.IsHermitian.eigenvalues₀`; the column
`l` of `Y_k` is the eigenvector of `λ_{l+1}` times `√λ_{l+1}`. The symmetry of `B` is an
argument, and the conditions on `D` and `λ_k > 0` are left to the statements that use it. -/
@[book "def:eym-classical-mds"]
noncomputable def eymClassicalMdsBook {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hB : (eymDoubleCentreBook D).IsHermitian) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i l =>
    (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i
        (Fintype.equivOfCardEq (Fintype.card_fin _)
          (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hk l))) *
      √(hB.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hk l)))

/-! ### Probabilistic principal components -/

/-- Probabilistic principal components: let `1 ≤ q < p`. The model of probabilistic principal
component analysis with `q` factors says that a row is `x = μ + W y + ε`, with `μ ∈ ℝ^p`,
`W ∈ ℝ^{p × q}`, `y ~ N(0, I_q)` and `ε ~ N(0, σ² I_p)` independent, and `σ² > 0`.

In Lean: the law of `x`, the image of the product of the standard normal laws of `y` and of
`z ~ N(0, I_p)` under `(y, z) ↦ μ + W y + σ z`, so that `ε = σ z`. The conditions `1 ≤ q < p` and
`σ ≠ 0` are left to the statements that use it. -/
@[book "def:eym-ppca"]
noncomputable def eymPpcaLawBook {p q : ℕ} (μ : Fin p → ℝ) (W : Matrix (Fin p) (Fin q) ℝ)
    (σ : ℝ) : MeasureTheory.Measure (Fin p → ℝ) :=
  ((MeasureTheory.Measure.pi fun _ : Fin q => ProbabilityTheory.gaussianReal 0 1).prod
      (MeasureTheory.Measure.pi fun _ : Fin p => ProbabilityTheory.gaussianReal 0 1)).map
    fun yz => μ + W *ᵥ yz.1 + σ • yz.2

end Math3.C5
