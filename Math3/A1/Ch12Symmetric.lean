/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Math3.A1.Ch01Vectors
import Math3.A1.Ch03Matrices

/-!
# A1 Chapter 12: Symmetric matrices and the spectral theorem

This module states and proves the results of Chapter 12 of the volume A1. A real `n × n` matrix
is `A : Matrix (Fin n) (Fin n) ℝ`, and it is symmetric when `A.IsSymm` (`Aᵀ = A`, the notion
`IsSymmetric` of Chapter 3). An orthogonal matrix is a member of Mathlib's
`Matrix.orthogonalGroup`, that is `Qᵀ Q = I`, and the columns of `Q` are `Q.col k`.

* The eigenvalues of a real symmetric matrix are real, with real eigenvectors, and eigenvectors
  for different eigenvalues are orthogonal.
* `IsSpectralDecomp A Q d` says `A = Q Λ Qᵀ` with `Q` orthogonal and `Λ = diagonal d`. A real
  matrix has one exactly when it is symmetric (from `Matrix.IsHermitian.spectral_theorem`), and
  then `A` is the sum of the rank one matrices `d k • q_k q_kᵀ`.
* `quadForm A` is the quadratic form `xᵀ A x`, and in the coordinates `y = Qᵀ x` it is a sum of
  squares `∑ λ_k y_k²`.
* `IsPosDef` and `IsPosSemidef` are positive definite and semidefinite matrices; they agree with
  `Matrix.PosDef` and `Matrix.PosSemidef`. The five tests (energy, eigenvalues, `Rᵀ R`, leading
  minors, pivots) are equivalent. The pivots are those of `elimStep` of Chapter 3, and the step
  from one size to the next is the Schur complement.
* `IsCholesky A L` is a Cholesky factorization `A = L Lᵀ`. It exists exactly for positive
  definite matrices, and it is unique (by the uniqueness of LU of Chapter 3).
* `rayleighQuot A x` is the Rayleigh quotient, which lies between the least and the greatest
  eigenvalue.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Matrix Finset

namespace Math3.A1

variable {n : ℕ}

/-! ### Real eigenvalues -/

/-- A real symmetric matrix is Hermitian. -/
theorem isHermitian_of_isSymm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    A.IsHermitian :=
  (conjTranspose_eq_transpose_of_trivial A).trans hA

/-- `(A x) · y = x · (A y)` for a symmetric matrix `A`. -/
theorem isSymm_mulVec_dotProduct {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (x y : Vec n) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  rw [mulVec_dotProduct_eq, hA.eq]

/-- Let `A` be a real symmetric `n × n` matrix.
1. Every root of the characteristic polynomial of `A` is a real number. For each eigenvalue
   there is a real eigenvector.
2. Eigenvectors for two different eigenvalues are orthogonal: if `A x = λ x` and `A y = μ y`
   with `λ ≠ μ`, then `x · y = 0`.

In Lean: a root `z` of the characteristic polynomial is a complex root of the polynomial with
real coefficients `A.charpoly`; the first part gives a real `r` with `z = r` and a real vector
`x ≠ 0` with `A x = r x`. -/
@[book "thm:symmetric-real-eigenvalues"]
theorem symmetric_real_eigenvalues {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (∀ z : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
      ∃ r : ℝ, z = r ∧ ∃ x : Vec n, x ≠ 0 ∧ A *ᵥ x = r • x) ∧
    (∀ (x y : Vec n) (l μ : ℝ), A *ᵥ x = l • x → A *ᵥ y = μ • y → l ≠ μ → x ⬝ᵥ y = 0) := by
  have hAH := isHermitian_of_isSymm hA
  refine ⟨fun z hz => ?_, fun x y l μ hx hy hne => ?_⟩
  · rw [hAH.charpoly_eq, Polynomial.map_prod, Polynomial.IsRoot.def, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hz
    obtain ⟨i, -, hi⟩ := hz
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    refine ⟨hAH.eigenvalues i, by simpa using hi, ⇑(hAH.eigenvectorBasis i), fun h0 => ?_,
      hAH.mulVec_eigenvectorBasis i⟩
    have h1 := hAH.eigenvectorBasis.orthonormal.1 i
    have h2 : hAH.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 (by simpa using h0)
    rw [h2, norm_zero] at h1
    exact zero_ne_one h1
  · have h1 := isSymm_mulVec_dotProduct hA x y
    rw [hx, hy, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    have h2 : (l - μ) * (x ⬝ᵥ y) = 0 := by rw [sub_mul, h1, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)

/-! ### The spectral theorem -/

/-- A spectral decomposition of a square matrix `A` is a factorization `A = Q Λ Qᵀ` with `Q`
orthogonal and `Λ` diagonal. The diagonal entries `λ_1, ..., λ_n` of `Λ` are the eigenvalues of
`A`, and the columns `q_1, ..., q_n` of `Q` are orthonormal eigenvectors: `A q_k = λ_k q_k`.

In Lean: `Λ = diagonal d`, and `Q` orthogonal means `Q ∈ Matrix.orthogonalGroup`, that is
`Qᵀ Q = I`. The last sentence of the book is `IsSpectralDecomp.eigen`. -/
@[book "def:spectral-decomposition"]
def IsSpectralDecomp (A Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) : Prop :=
  Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ A = Q * diagonal d * Qᵀ

theorem col_dotProduct_col (Q : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) :
    Q.col j ⬝ᵥ Q.col k = (Qᵀ * Q) j k := by
  simp [dotProduct, Matrix.mul_apply]

/-- In a spectral decomposition `A = Q Λ Qᵀ` the columns of `Q` are orthonormal eigenvectors of
`A`, and the diagonal entries of `Λ` are their eigenvalues. -/
theorem IsSpectralDecomp.eigen {A Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (h : IsSpectralDecomp A Q d) :
    (∀ k, A *ᵥ Q.col k = d k • Q.col k) ∧
      ∀ j k, Q.col j ⬝ᵥ Q.col k = if j = k then 1 else 0 := by
  obtain ⟨hQ, hA⟩ := h
  have hQ' : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  have hAQ : A * Q = Q * diagonal d := by
    rw [hA, Matrix.mul_assoc, hQ', Matrix.mul_one]
  refine ⟨fun k => funext fun i => ?_, fun j k => by
    rw [col_dotProduct_col, hQ']; exact Matrix.one_apply⟩
  have := congrFun (congrFun hAQ i) k
  rw [mul_diagonal, Matrix.mul_apply] at this
  simpa [mulVec, dotProduct, mul_comm] using this

/-- Orthonormal eigenvectors `q_k` (the columns of `Q`) with eigenvalues `d k` give a spectral
decomposition `A = Q Λ Qᵀ`. -/
theorem isSpectralDecomp_of_eigen {A Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hQ : ∀ j k, Q.col j ⬝ᵥ Q.col k = if j = k then 1 else 0)
    (hA : ∀ k, A *ᵥ Q.col k = d k • Q.col k) : IsSpectralDecomp A Q d := by
  have hQ' : Qᵀ * Q = 1 := by
    ext j k
    rw [← col_dotProduct_col, hQ]
    exact Matrix.one_apply.symm
  have hQ'' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ'
  have hAQ : A * Q = Q * diagonal d := by
    ext i k
    have := congrFun (hA k) i
    simp only [mulVec, dotProduct, col_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_diagonal, Matrix.mul_apply]
    simp only [this, mul_comm]
  refine ⟨(mem_orthogonalGroup_iff' (Fin n) ℝ).mpr hQ', ?_⟩
  calc A = A * Q * Qᵀ := by rw [Matrix.mul_assoc, hQ'', Matrix.mul_one]
    _ = Q * diagonal d * Qᵀ := by rw [hAQ]

/-- A real square matrix `A` has a spectral decomposition `A = Q Λ Qᵀ` with real `Q` and `Λ` if
and only if `A` is symmetric. -/
@[book "thm:spectral-real"]
theorem spectral_real (A : Matrix (Fin n) (Fin n) ℝ) :
    (∃ Q d, IsSpectralDecomp A Q d) ↔ A.IsSymm := by
  constructor
  · rintro ⟨Q, d, -, rfl⟩
    simp [IsSymm, transpose_mul, Matrix.mul_assoc]
  · intro hA
    have hAH := isHermitian_of_isSymm hA
    refine ⟨hAH.eigenvectorUnitary, hAH.eigenvalues, hAH.eigenvectorUnitary.2, ?_⟩
    conv_lhs => rw [hAH.spectral_theorem]
    simp [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

/-- The matrix `q qᵀ` of a vector `q`. For a unit vector it is the projection on the line of
`q`. -/
def rankOneProj (q : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  vecMulVec q q

theorem rankOneProj_mulVec (q x : Vec n) : rankOneProj q *ᵥ x = (q ⬝ᵥ x) • q := by
  ext i
  simp [rankOneProj, mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]

theorem rankOneProj_mul (p q : Vec n) :
    rankOneProj p * rankOneProj q = (p ⬝ᵥ q) • vecMulVec p q := by
  ext i j
  simp [rankOneProj, Matrix.mul_apply, vecMulVec_apply, dotProduct, Finset.mul_sum,
    mul_comm, mul_left_comm]

/-- If `A = Q Λ Qᵀ` with columns `q_1, ..., q_n` of `Q`, then
`A = λ_1 q_1 q_1ᵀ + λ_2 q_2 q_2ᵀ + ... + λ_n q_n q_nᵀ` and `A x = ∑ λ_k (q_k · x) q_k`.
Each `P_k = q_k q_kᵀ` is symmetric, has rank 1, satisfies `P_k² = P_k` and `P_j P_k = 0` for
`j ≠ k`, and `P_1 + ... + P_n = I`. -/
@[book "prop:spectral-sum"]
theorem spectral_sum {A Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (h : IsSpectralDecomp A Q d) :
    A = ∑ k, d k • rankOneProj (Q.col k) ∧
      (∀ x, A *ᵥ x = ∑ k, (d k * (Q.col k ⬝ᵥ x)) • Q.col k) ∧
      (∀ k, (rankOneProj (Q.col k)).IsSymm ∧ (rankOneProj (Q.col k)).rank = 1 ∧
        rankOneProj (Q.col k) * rankOneProj (Q.col k) = rankOneProj (Q.col k)) ∧
      (∀ j k, j ≠ k → rankOneProj (Q.col j) * rankOneProj (Q.col k) = 0) ∧
      ∑ k, rankOneProj (Q.col k) = 1 := by
  have horth := h.eigen.2
  have hQ'' : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff (Fin n) ℝ).mp h.1
  have hsum : A = ∑ k, d k • rankOneProj (Q.col k) := by
    conv_lhs => rw [h.2]
    ext i j
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply, Matrix.sum_apply,
      Matrix.smul_apply, rankOneProj, vecMulVec_apply, col_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨hsum, fun x => ?_, fun k => ⟨?_, ?_, ?_⟩, fun j k hjk => ?_, ?_⟩
  · rw [hsum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mulVec, rankOneProj_mulVec, smul_smul]
  · ext i j
    simp [rankOneProj, vecMulVec_apply, mul_comm]
  · have hq : Q.col k ⬝ᵥ Q.col k = 1 := by rw [horth, ite_eq_left rfl]
    have hne : Q.col k ≠ 0 := fun h0 => by rw [h0, dotProduct_zero] at hq; exact zero_ne_one hq
    have hrange : LinearMap.range (rankOneProj (Q.col k)).mulVecLin =
        Submodule.span ℝ {Q.col k} := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        rw [mulVecLin_apply, rankOneProj_mulVec]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact ⟨Q.col k, by rw [mulVecLin_apply, rankOneProj_mulVec, hq, one_smul]⟩
    rw [Matrix.rank, hrange, finrank_span_singleton hne]
  · rw [rankOneProj_mul, horth, ite_eq_left rfl, one_smul]
    rfl
  · rw [rankOneProj_mul, horth, ite_eq_right hjk, zero_smul]
  · rw [← hQ'']
    ext i j
    simp [rankOneProj, Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply]

/-! ### Quadratic forms and principal axes -/

/-- A quadratic form on `ℝ^n` is a function `q(x) = xᵀ A x = ∑_i ∑_j a_ij x_i x_j` with a
symmetric `n × n` matrix `A`, the matrix of the form.

In Lean: `quadForm A` is the function for any square matrix `A`; the book takes `A` symmetric. -/
@[book "def:quadratic-form"]
def quadForm (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) : ℝ :=
  ∑ i, ∑ j, A i j * x i * x j

/-- The quadratic form is `x · (A x)`, and it is Mathlib's quadratic form `A.toQuadraticForm'`. -/
theorem quadForm_eq (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) :
    quadForm A x = x ⬝ᵥ (A *ᵥ x) ∧ quadForm A x = A.toQuadraticForm' x := by
  have h : quadForm A x = x ⬝ᵥ (A *ᵥ x) := by
    simp only [quadForm, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨h, ?_⟩
  rw [h]
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']

/-- Let `A = Q Λ Qᵀ` be a spectral decomposition of the symmetric matrix `A`, and give each `x`
the new coordinates `y = Qᵀ x`, that is, `y_k = q_k · x`. Then
`xᵀ A x = λ_1 y_1² + λ_2 y_2² + ... + λ_n y_n²`.

In Lean: `A` is symmetric because it has a spectral decomposition. -/
@[book "cor:principal-axes"]
theorem principal_axes {A Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (h : IsSpectralDecomp A Q d) (x : Vec n) :
    (∀ k, (Qᵀ *ᵥ x) k = Q.col k ⬝ᵥ x) ∧ quadForm A x = ∑ k, d k * (Qᵀ *ᵥ x) k ^ 2 := by
  refine ⟨fun k => by simp [mulVec, dotProduct], ?_⟩
  rw [(quadForm_eq A x).1, h.2, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm,
    mulVec_dotProduct_eq]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### Positive definite matrices -/

/-- A symmetric matrix `A` is positive definite when `xᵀ A x > 0` for every vector `x ≠ 0`. -/
@[book "def:positive-definite"]
def IsPosDef (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ ∀ x : Vec n, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)

/-- A symmetric matrix `A` is positive semidefinite when `xᵀ A x ≥ 0` for every vector `x`. -/
@[book "def:positive-semidefinite"]
def IsPosSemidef (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ ∀ x : Vec n, 0 ≤ x ⬝ᵥ (A *ᵥ x)

/-- The positive definite matrices of the book are Mathlib's `Matrix.PosDef`. -/
theorem isPosDef_iff (A : Matrix (Fin n) (Fin n) ℝ) : IsPosDef A ↔ A.PosDef := by
  rw [posDef_iff_dotProduct_mulVec, IsHermitian, conjTranspose_eq_transpose_of_trivial]
  simp [IsPosDef, IsSymm]

/-- The positive semidefinite matrices of the book are Mathlib's `Matrix.PosSemidef`. -/
theorem isPosSemidef_iff (A : Matrix (Fin n) (Fin n) ℝ) : IsPosSemidef A ↔ A.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec, IsHermitian, conjTranspose_eq_transpose_of_trivial]
  simp [IsPosSemidef, IsSymm]

/-- The leading `k × k` submatrix `A_k` of `A`: its first `k` rows and columns. -/
def leadingSub (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) : Matrix (Fin k) (Fin k) ℝ :=
  A.submatrix (Fin.castLE hk) (Fin.castLE hk)

/-- Elimination without row exchanges reaches `n` pivots, and all of them are positive: the
first pivot `a_11` is positive, and so are the pivots of the matrix `elimStep A` left after
the first step. -/
def PosPivots : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ → Prop
  | 0, _ => True
  | n + 1, A => 0 < A 0 0 ∧ PosPivots n (elimStep A)

/-- One step of elimination keeps the determinant up to the pivot: `det A = a_11 det A'`. -/
theorem det_eq_mul_det_elimStep {K : Type*} [Field K] (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (h : A 0 0 ≠ 0) : A.det = A 0 0 * (elimStep A).det := by
  let c : Fin (n + 1) → K := Fin.cons 0 fun i => A i.succ 0 / A 0 0
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j => A i j - c i * A 0 j
  have hB0 : ∀ j, B 0 j = A 0 j := fun j => by simp [B, c]
  have hdet : A.det = B.det :=
    det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) fun i j => by
      rw [hB0]; simp [B]
  rw [hdet, det_succ_column_zero, Fin.sum_univ_succ]
  have hrest : ∀ i : Fin n, B i.succ 0 = 0 := fun i => by
    simp [B, c, div_mul_cancel₀ _ h]
  have hsub : B.submatrix Fin.succ Fin.succ = elimStep A := by
    ext i j
    simp [B, c, elimStep]
  simp [hrest, hB0, hsub]

theorem elimStep_leadingSub (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k : ℕ) (hk : k ≤ n) :
    elimStep (leadingSub A (k + 1) (by omega)) = leadingSub (elimStep A) k hk := by
  ext i j
  simp [elimStep, leadingSub]

theorem leadingSub_zero_zero (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k : ℕ)
    (hk : k + 1 ≤ n + 1) : leadingSub A (k + 1) hk 0 0 = A 0 0 :=
  rfl

/-- The pivots are positive exactly when the leading determinants are positive. -/
theorem posPivots_iff_det : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    PosPivots n A ↔ ∀ k (hk : k ≤ n), 0 < (leadingSub A k hk).det
  | 0, A => by
    refine iff_of_true trivial fun k hk => ?_
    obtain rfl : k = 0 := by omega
    simp
  | n + 1, A => by
    rw [PosPivots, posPivots_iff_det n]
    constructor
    · rintro ⟨h0, h⟩ k hk
      cases k with
      | zero => simp
      | succ k =>
        rw [det_eq_mul_det_elimStep _ (by rw [leadingSub_zero_zero]; exact h0.ne'),
          leadingSub_zero_zero, elimStep_leadingSub _ k (by omega)]
        exact mul_pos h0 (h k _)
    · intro h
      have h0 : 0 < A 0 0 := by
        have := h 1 (by omega)
        rwa [det_unique] at this
      refine ⟨h0, fun k hk => ?_⟩
      have := h (k + 1) (by omega)
      rw [det_eq_mul_det_elimStep _ (by rw [leadingSub_zero_zero]; exact h0.ne'),
        leadingSub_zero_zero, elimStep_leadingSub _ k hk] at this
      exact (mul_pos_iff_of_pos_left h0).mp this

theorem isSymm_elimStep {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsSymm) :
    (elimStep A).IsSymm := by
  ext i j
  simp only [transpose_apply, elimStep, of_apply]
  rw [hA.apply i.succ j.succ, hA.apply 0 i.succ, hA.apply 0 j.succ]
  ring

/-- The energy `xᵀ A x` after one step of elimination: with `a = a_11`, `s = ∑ a_1j x_j` over
`j ≥ 2`, and `y` the vector `x` without its first entry,
`xᵀ A x = a (x_1 + s / a)² + yᵀ A' y`, where `A' = elimStep A` is the Schur complement. -/
theorem energy_eq_schur {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsSymm)
    (h0 : A 0 0 ≠ 0) (x : Vec (n + 1)) :
    x ⬝ᵥ (A *ᵥ x) = A 0 0 * (x 0 + (∑ j : Fin n, A 0 j.succ * x j.succ) / A 0 0) ^ 2 +
      Fin.tail x ⬝ᵥ (elimStep A *ᵥ Fin.tail x) := by
  have hs : ∀ i : Fin n, A i.succ 0 = A 0 i.succ := fun i => hA.apply 0 i.succ
  have hL : x ⬝ᵥ (A *ᵥ x) = A 0 0 * x 0 ^ 2 + 2 * x 0 * (∑ j : Fin n, A 0 j.succ * x j.succ) +
      ∑ i : Fin n, x i.succ * ∑ j : Fin n, A i.succ j.succ * x j.succ := by
    simp only [dotProduct, mulVec, Fin.sum_univ_succ, hs, mul_add, Finset.sum_add_distrib]
    have : ∑ i : Fin n, x i.succ * (A 0 i.succ * x 0) =
        x 0 * ∑ j : Fin n, A 0 j.succ * x j.succ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    ring
  have hR : Fin.tail x ⬝ᵥ (elimStep A *ᵥ Fin.tail x) =
      ∑ i : Fin n, x i.succ * ∑ j : Fin n, A i.succ j.succ * x j.succ -
        (∑ j : Fin n, A 0 j.succ * x j.succ) ^ 2 / A 0 0 := by
    simp only [dotProduct, mulVec, elimStep, of_apply, Fin.tail, hs]
    have : ∀ i : Fin n, ∑ j : Fin n, (A i.succ j.succ - A 0 i.succ / A 0 0 * A 0 j.succ) *
        x j.succ = ∑ j : Fin n, A i.succ j.succ * x j.succ -
          A 0 i.succ / A 0 0 * ∑ j : Fin n, A 0 j.succ * x j.succ := by
      intro i
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [this, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [sq, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hL, hR]
  field_simp
  ring

/-- For a symmetric `A` of size `n + 1`, the energy test holds for `A` exactly when the first
pivot is positive and the energy test holds for `elimStep A`. -/
theorem energy_succ_iff {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsSymm) :
    (∀ x : Vec (n + 1), x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) ↔
      0 < A 0 0 ∧ ∀ y : Vec n, y ≠ 0 → 0 < y ⬝ᵥ (elimStep A *ᵥ y) := by
  constructor
  · intro h
    have h0 : 0 < A 0 0 := by
      have := h (Pi.single 0 1) (by simp)
      simpa using this
    refine ⟨h0, fun y hy => ?_⟩
    let x : Vec (n + 1) := Fin.cons (-(∑ j : Fin n, A 0 j.succ * y j) / A 0 0) y
    have hx : x ≠ 0 := fun hx => hy (funext fun j => by
      have := congrFun hx j.succ
      simpa [x] using this)
    have := h x hx
    rw [energy_eq_schur hA h0.ne'] at this
    simpa [x, neg_div] using this
  · rintro ⟨h0, h⟩ x hx
    rw [energy_eq_schur hA h0.ne']
    by_cases hy : Fin.tail x = 0
    · have hx0 : x 0 ≠ 0 := fun h' => hx (by
        rw [← Fin.cons_self_tail x, hy, h']
        ext i
        cases i using Fin.cases <;> simp)
      have hs : ∀ j : Fin n, x j.succ = 0 := fun j => congrFun hy j
      simp only [hs, mul_zero, Finset.sum_const_zero, zero_div, add_zero, hy, mulVec_zero,
        dotProduct_zero]
      positivity
    · have := h _ hy
      positivity

/-- For a symmetric matrix the energy test is the pivot test. -/
theorem energy_iff_posPivots : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
    ((∀ x : Vec n, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) ↔ PosPivots n A)
  | 0, _, _ => iff_of_true (fun x hx => absurd (Subsingleton.elim x 0) hx) trivial
  | n + 1, A, hA => by
    rw [energy_succ_iff hA, PosPivots, energy_iff_posPivots n _ (isSymm_elimStep hA)]

/-! ### Cholesky factorization -/

/-- A Cholesky factorization of a square matrix `A` is a factorization `A = L Lᵀ` in which `L`
is lower triangular with positive entries on its diagonal. -/
@[book "def:cholesky-factorization"]
def IsCholesky (A L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ A = L * Lᵀ

/-- The factor `L` of one step of Cholesky: `√a_11` in the corner, the column `a_i1 / √a_11`
below it, and `L'` below and to the right. -/
noncomputable def cholStep (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (L' : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → ℝ) (Fin.cons (√(A 0 0)) 0)
    fun i => Fin.cons (A i.succ 0 / √(A 0 0)) (L' i))

theorem isCholesky_step {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsSymm)
    (h0 : 0 < A 0 0) {L' : Matrix (Fin n) (Fin n) ℝ} (h : IsCholesky (elimStep A) L') :
    IsCholesky A (cholStep A L') := by
  obtain ⟨hL, hpos, hS⟩ := h
  have hr : 0 < √(A 0 0) := Real.sqrt_pos.mpr h0
  have hrr : √(A 0 0) * √(A 0 0) = A 0 0 := Real.mul_self_sqrt h0.le
  refine ⟨fun i j hij => ?_, fun i => ?_, ?_⟩
  · change i < j at hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j => simp [cholStep]
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j => simpa [cholStep] using hL (Fin.succ_lt_succ_iff.mp hij)
  · induction i using Fin.cases with
    | zero => simpa [cholStep] using hr
    | succ i => simpa [cholStep] using hpos i
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp [cholStep, hrr]
      | succ j =>
        simp only [cholStep, of_apply, transpose_apply, Fin.cons_zero, Fin.cons_succ,
          Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        rw [hA.apply 0 j.succ]
        field_simp
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [cholStep, of_apply, transpose_apply, Fin.cons_zero, Fin.cons_succ,
          Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        field_simp
      | succ j =>
        have hij := congrFun (congrFun hS i) j
        simp only [elimStep, of_apply, Matrix.mul_apply, transpose_apply] at hij
        simp only [cholStep, of_apply, transpose_apply, Fin.cons_zero, Fin.cons_succ]
        rw [← hij, hA.apply 0 j.succ]
        field_simp
        rw [Real.sq_sqrt h0.le]
        ring

/-- A symmetric matrix with positive pivots has a Cholesky factorization. -/
theorem exists_isCholesky : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
    PosPivots n A → ∃ L, IsCholesky A L
  | 0, A, _, _ => ⟨1, fun i => i.elim0, fun i => i.elim0, by ext i; exact i.elim0⟩
  | n + 1, A, hA, ⟨h0, h⟩ => by
    obtain ⟨L', hL'⟩ := exists_isCholesky n (elimStep A) (isSymm_elimStep hA) h
    exact ⟨_, isCholesky_step hA h0 hL'⟩

theorem IsCholesky.det_pos {A L : Matrix (Fin n) (Fin n) ℝ} (h : IsCholesky A L) :
    0 < L.det := by
  rw [det_of_isLowerTriangular L h.1]
  exact Finset.prod_pos fun i _ => h.2.1 i

/-- A matrix with a Cholesky factorization is positive definite. -/
theorem IsCholesky.isPosDef {A L : Matrix (Fin n) (Fin n) ℝ} (h : IsCholesky A L) :
    IsPosDef A := by
  have hdet : Lᵀ.det ≠ 0 := by rw [det_transpose]; exact h.det_pos.ne'
  obtain ⟨-, -, hA⟩ := h
  refine ⟨hA ▸ isSymm_mul_transpose_self L, fun x hx => ?_⟩
  have hLx : Lᵀ *ᵥ x ≠ 0 := fun h0 =>
    hx ((mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hdet.isUnit))
      (h0.trans (mulVec_zero _).symm))
  rw [hA, ← mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_eq]
  exact lt_of_le_of_ne (dot_self_nonneg _) (fun h0 => hLx (dotProduct_self_eq_zero.mp h0.symm))

/-- A real symmetric matrix has a Cholesky factorization if and only if it is positive definite,
and then the factorization is unique.

In Lean: `IsPosDef A` contains `A` symmetric, and a matrix `L Lᵀ` is always symmetric, so the
statement holds for every real square matrix `A`. -/
@[book "thm:cholesky"]
theorem cholesky (A : Matrix (Fin n) (Fin n) ℝ) :
    ((∃ L, IsCholesky A L) ↔ IsPosDef A) ∧
      ∀ L₁ L₂, IsCholesky A L₁ → IsCholesky A L₂ → L₁ = L₂ := by
  refine ⟨⟨fun ⟨L, hL⟩ => hL.isPosDef, fun ⟨hA, h⟩ =>
    exists_isCholesky n A hA ((energy_iff_posPivots n A hA).mp h)⟩, fun L₁ L₂ h₁ h₂ => ?_⟩
  -- `A = M U` with `M = L D⁻¹` unit lower triangular and `U = D Lᵀ`, where `D = diag L`.
  let M : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun L => Matrix.of fun i j => L i j / L j j
  let U : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun L => Matrix.of fun i j => L i i * L j i
  have hLU : ∀ L, IsCholesky A L → IsLU A (M L) (U L) := by
    rintro L ⟨hL, hpos, hA⟩
    refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, ?_⟩
    · simp [M, hL hij]
    · simp [M, (hpos i).ne']
    · simp [U, hL (show OrderDual.toDual i < OrderDual.toDual j from hij)]
    · rw [hA]
      ext i j
      simp only [Matrix.mul_apply, transpose_apply, M, U, of_apply]
      exact Finset.sum_congr rfl fun k _ => by field_simp [(hpos k).ne']
  have hAu : IsUnit A := by
    rw [isUnit_iff_isUnit_det, h₁.2.2, det_mul, det_transpose]
    exact (mul_pos h₁.det_pos h₁.det_pos).ne'.isUnit
  obtain ⟨hM, hU⟩ := isLU_unique hAu (hLU L₁ h₁) (hLU L₂ h₂)
  have hd : ∀ i, L₁ i i = L₂ i i := fun i => by
    have := congrFun (congrFun hU i) i
    simp only [U, of_apply] at this
    nlinarith [h₁.2.1 i, h₂.2.1 i]
  ext i j
  have := congrFun (congrFun hM i) j
  simp only [M, of_apply, hd j] at this
  rwa [div_left_inj₀ (h₂.2.1 j).ne'] at this

/-! ### Tests for a positive definite matrix -/

/-- For a real symmetric `n × n` matrix `A` the following are equivalent.
1. Energy: `xᵀ A x > 0` for every `x ≠ 0`.
2. Eigenvalues: all the eigenvalues of `A` are positive.
3. Factors: `A = Rᵀ R` for some matrix `R`, possibly rectangular, with independent columns.
4. Minors: `det A_k > 0` for `k = 1, ..., n`.
5. Pivots: elimination without row exchanges reaches `n` pivots, and all of them are positive.

In Lean: the eigenvalues are the real `μ` with `A x = μ x` for some `x ≠ 0`, `A_k` is
`leadingSub A k hk`, and the pivots are those of `PosPivots`. -/
@[book "thm:positive-definite-tests"]
theorem positive_definite_tests {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    List.TFAE [
      ∀ x : Vec n, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x),
      ∀ (μ : ℝ) (x : Vec n), x ≠ 0 → A *ᵥ x = μ • x → 0 < μ,
      ∃ (m : ℕ) (R : Matrix (Fin m) (Fin n) ℝ), LinearIndependent ℝ R.col ∧ A = Rᵀ * R,
      ∀ k (hk : k ≤ n), 1 ≤ k → 0 < (leadingSub A k hk).det,
      PosPivots n A] := by
  tfae_have 1 → 2 := by
    intro h μ x hx hAx
    have h1 := h x hx
    rw [hAx, dotProduct_smul, smul_eq_mul] at h1
    have h2 : 0 < x ⬝ᵥ x :=
      lt_of_le_of_ne (dot_self_nonneg x) (fun h0 => hx (dotProduct_self_eq_zero.mp h0.symm))
    exact pos_of_mul_pos_left h1 h2.le
  tfae_have 2 → 1 := by
    intro h x hx
    obtain ⟨Q, d, hQd⟩ := (spectral_real A).mpr hA
    have hd : ∀ k, 0 < d k := fun k => by
      have hq : Q.col k ⬝ᵥ Q.col k = 1 := by rw [hQd.eigen.2, ite_eq_left rfl]
      exact h (d k) (Q.col k)
        (fun h0 => by rw [h0, dotProduct_zero] at hq; exact zero_ne_one hq) (hQd.eigen.1 k)
    have hy : Qᵀ *ᵥ x ≠ 0 := fun h0 => hx (by
      rw [← one_mulVec x, ← (mem_orthogonalGroup_iff (Fin n) ℝ).mp hQd.1, ← mulVec_mulVec, h0,
        mulVec_zero])
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hy
    rw [← (quadForm_eq A x).1, (principal_axes hQd x).2]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hd i).le (sq_nonneg _))
      ⟨k, Finset.mem_univ k, mul_pos (hd k) (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hk).symm)⟩
  tfae_have 1 → 3 := by
    intro h
    obtain ⟨L, hL⟩ := exists_isCholesky n A hA ((energy_iff_posPivots n A hA).mp h)
    refine ⟨n, Lᵀ, ?_, by rw [transpose_transpose, hL.2.2]⟩
    rw [← mulVec_injective_iff, mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det,
      det_transpose]
    exact hL.det_pos.ne'.isUnit
  tfae_have 3 → 1 := by
    rintro ⟨m, R, hR, rfl⟩ x hx
    have hRx : R *ᵥ x ≠ 0 := fun h0 =>
      hx (mulVec_injective_iff.mpr hR (h0.trans (mulVec_zero _).symm))
    rw [← mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_eq, transpose_transpose]
    exact lt_of_le_of_ne (dot_self_nonneg _) (fun h0 => hRx (dotProduct_self_eq_zero.mp h0.symm))
  tfae_have 1 ↔ 5 := energy_iff_posPivots n A hA
  tfae_have 4 ↔ 5 := by
    rw [posPivots_iff_det]
    refine ⟨fun h k hk => ?_, fun h k hk _ => h k hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp
    · exact h k hk hk1
  tfae_finish

/-! ### The Rayleigh quotient -/

/-- The Rayleigh quotient of a symmetric matrix `A` at a vector `x ≠ 0` is
`R(x) = xᵀ A x / xᵀ x`. -/
@[book "def:rayleigh-quotient"]
noncomputable def rayleighQuot (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) : ℝ :=
  x ⬝ᵥ (A *ᵥ x) / (x ⬝ᵥ x)

/-- Let `A` be symmetric with eigenvalues `λ_1 ≥ λ_2 ≥ ... ≥ λ_n` and orthonormal eigenvectors
`q_1, ..., q_n`. For every `x ≠ 0`, `λ_n ≤ R(x) ≤ λ_1`. The maximum `λ_1` is reached at
`x = q_1`, and the minimum `λ_n` at `x = q_n`.

In Lean: the size is `n + 1`, so that `λ_1` is `l 0` and `λ_n` is `l (Fin.last n)`. The matrix
`A` is symmetric because it has `n + 1` orthonormal eigenvectors, so this is not a hypothesis. -/
@[book "thm:rayleigh"]
theorem rayleigh {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {q : Fin (n + 1) → Vec (n + 1)}
    {l : Fin (n + 1) → ℝ} (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0)
    (hAq : ∀ k, A *ᵥ q k = l k • q k) (hl : Antitone l) :
    (∀ x : Vec (n + 1), x ≠ 0 →
      l (Fin.last n) ≤ rayleighQuot A x ∧ rayleighQuot A x ≤ l 0) ∧
      rayleighQuot A (q 0) = l 0 ∧ rayleighQuot A (q (Fin.last n)) = l (Fin.last n) := by
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i k => q k i
  have hQc : ∀ k, Q.col k = q k := fun k => rfl
  have hA : IsSpectralDecomp A Q l := isSpectralDecomp_of_eigen (by simpa [hQc] using hq)
    (by simpa [hQc] using hAq)
  have h1 : IsSpectralDecomp 1 Q (fun _ => 1) := isSpectralDecomp_of_eigen
    (by simpa [hQc] using hq) (by simp)
  have hval : ∀ k, rayleighQuot A (q k) = l k := fun k => by
    rw [rayleighQuot, hAq, dotProduct_smul, smul_eq_mul, hq, ite_eq_left rfl, mul_one, div_one]
  refine ⟨fun x hx => ?_, hval 0, hval _⟩
  have hnum := (principal_axes hA x).2
  have hden := (principal_axes h1 x).2
  rw [(quadForm_eq A x).1] at hnum
  rw [(quadForm_eq 1 x).1, one_mulVec] at hden
  simp only [one_mul] at hden
  have hpos : 0 < x ⬝ᵥ x :=
    lt_of_le_of_ne (dot_self_nonneg x) (fun h0 => hx (dotProduct_self_eq_zero.mp h0.symm))
  rw [rayleighQuot, le_div_iff₀ hpos, div_le_iff₀ hpos, hnum, hden, Finset.mul_sum,
    Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (hl (Fin.le_last k)) (sq_nonneg _),
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hl (Fin.zero_le k)) (sq_nonneg _)⟩

end Math3.A1
