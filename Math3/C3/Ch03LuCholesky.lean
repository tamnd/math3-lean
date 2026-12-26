/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Order.LiminfLimsup
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 3: LU and Cholesky factorization

This file states the chapter on Gaussian elimination, its pivoting strategies, the Schur
complement and the symmetric factorizations. It covers:

* the ratio of flops to numbers moved in the three levels of the BLAS, and rook pivoting;
* the Schur complement, block elimination, and the Schur complements of positive definite
  matrices;
* the LDLᵀ factorization and the choice of pivot of Bunch and Kaufman;
* iterative refinement with an inexact update.

Not stated here: Wilkinson's matrix, blocked algorithms and the BLAS, the growth of the pivoting
strategies, the Schur complements of diagonally dominant matrices, LDLᵀ without pivoting, the
growth of Bunch-Kaufman pivoting, condition estimators and Hager's method. The handbook gives the
reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Filter Matrix Topology
open scoped ComplexOrder

namespace Math3.C3

/-- **Flops per number moved.** For vectors of length $n$ and matrices of order $n$, count the
numbers that an operation reads or writes once each. Then $y \leftarrow \alpha x + y$ does $2n$
flops on $3n$ numbers, $y \leftarrow A x + y$ does $2n^{2}$ flops on $n^{2} + 3n$ numbers, and
$C \leftarrow A B + C$ does $2n^{3}$ flops on $4n^{2}$ numbers. So the ratios of flops to numbers
moved are $\frac{2}{3}$, less than 2, and $\frac{n}{2}$.

In Lean: `n ≥ 1`, and the three ratios are computed from the counts.

Partial: The counts of flops and of numbers are taken from the text; their derivation from the
operations is left out. -/
@[book "prop:luc-blas-ratio"]
theorem luc_blas_ratio {n : ℕ} (hn : 0 < n) :
    (2 * n : ℝ) / (3 * n) = 2 / 3 ∧ (2 * n ^ 2 : ℝ) / (n ^ 2 + 3 * n) < 2 ∧
      (2 * n ^ 3 : ℝ) / (4 * n ^ 2) = n / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_div_iff (mul_pos (by norm_num) hn').ne' (by norm_num)]
    ring
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [div_eq_div_iff (mul_pos (by norm_num) (pow_pos hn' 2)).ne' (by norm_num)]
    ring

/-- **Rook pivoting.** At step $k$ of elimination, rook pivoting takes as the pivot an entry of
the active block that is largest in absolute value in its row and also in its column of the
block. It finds one by a search that alternates between columns and rows. Start with column $k$
and its largest entry. Then take the largest entry in the row of that entry, then the largest in
the column of the new entry. Go on in this way until an entry is largest in both its row and its
column. Rows and columns are exchanged to bring the pivot to position $(k, k)$. So the result is
$PAQ = LU$ as for complete pivoting.

In Lean: `LucRookPivot S i j` says that the entry `(i, j)` of the active block `S` is largest in
absolute value in its row and in its column, the property that rook pivoting asks of its pivot.

Partial: The alternating search that finds the pivot and the exchanges are left out. -/
@[book "def:luc-rook"]
def LucRookPivot {m n : Type*} (S : Matrix m n ℝ) (i : m) (j : n) : Prop :=
  (∀ j', |S i j'| ≤ |S i j|) ∧ ∀ i', |S i' j| ≤ |S i j|

/-- **Schur complement.** Let $A$ be an $n \times n$ matrix in the block form
$A = \begin{pmatrix} A_{11} & A_{12} \\ A_{21} & A_{22} \end{pmatrix}$, with $A_{11}$ of order
$k$ and invertible. The Schur complement of $A_{11}$ in $A$ is the matrix of order $n - k$
$S = A_{22} - A_{21} A_{11}^{-1} A_{12}$.

In Lean: the blocks are indexed by any finite types `m` and `n`, over a commutative ring, and
`A₁₁⁻¹` is Mathlib's inverse of a matrix. -/
@[book "def:luc-schur-complement"]
noncomputable def lucSchur {K m n : Type*} [CommRing K] [Fintype m] [DecidableEq m]
    (A₁₁ : Matrix m m K) (A₁₂ : Matrix m n K) (A₂₁ : Matrix n m K) (A₂₂ : Matrix n n K) :
    Matrix n n K :=
  A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂

/-- **Block elimination.** Let $A$, $A_{11}$ and $S$ be as in the definition of the Schur
complement.
1. $A = \begin{pmatrix} I & 0 \\ A_{21} A_{11}^{-1} & I \end{pmatrix} \begin{pmatrix} A_{11} &
   A_{12} \\ 0 & S \end{pmatrix}$, and $\det A = \det A_{11} \cdot \det S$.
2. $A$ is invertible if and only if $S$ is, and then the block $(2, 2)$ of $A^{-1}$ is $S^{-1}$.
3. If elimination without pivoting runs $k$ steps on $A$ with nonzero pivots, then the active
   block after these $k$ steps is $S$.

In Lean: `A` is `fromBlocks A₁₁ A₁₂ A₂₁ A₂₂` over a commutative ring, and `A₁₁` is invertible
when its determinant is a unit. The determinant part is Mathlib's `det_fromBlocks₁₁`.

Partial: Part 3, on the active block of elimination, is left out. -/
@[book "prop:luc-schur-det"]
theorem luc_schur_det {K m n : Type*} [CommRing K] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {A₁₁ : Matrix m m K} (A₁₂ : Matrix m n K) (A₂₁ : Matrix n m K)
    (A₂₂ : Matrix n n K) (h : IsUnit A₁₁.det) :
    fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ =
        fromBlocks 1 0 (A₂₁ * A₁₁⁻¹) 1 * fromBlocks A₁₁ A₁₂ 0 (lucSchur A₁₁ A₁₂ A₂₁ A₂₂) ∧
      (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).det = A₁₁.det * (lucSchur A₁₁ A₁₂ A₂₁ A₂₂).det ∧
      (IsUnit (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) ↔ IsUnit (lucSchur A₁₁ A₁₂ A₂₁ A₂₂)) ∧
      (IsUnit (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) →
        (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹.toBlocks₂₂ = (lucSchur A₁₁ A₁₂ A₂₁ A₂₂)⁻¹) := by
  have : Invertible A₁₁ := invertibleOfIsUnitDet A₁₁ h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_zero, lucSchur,
      Matrix.mul_assoc, nonsing_inv_mul _ h, Matrix.mul_one, add_sub_cancel]
  · rw [det_fromBlocks₁₁]
    simp only [invOf_eq_nonsing_inv, lucSchur]
  · rw [isUnit_fromBlocks_iff_of_invertible₁₁]
    simp only [invOf_eq_nonsing_inv, lucSchur]
  · intro hA
    have hS : IsUnit (A₂₂ - A₂₁ * ⅟A₁₁ * A₁₂) := isUnit_fromBlocks_iff_of_invertible₁₁.mp hA
    have : Invertible (A₂₂ - A₂₁ * ⅟A₁₁ * A₁₂) := hS.invertible
    have : Invertible (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) := hA.invertible
    rw [← invOf_eq_nonsing_inv (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂), invOf_fromBlocks₁₁_eq,
      toBlocks_fromBlocks₂₂]
    simp only [invOf_eq_nonsing_inv, lucSchur]

/-- **Schur complements of positive definite matrices.** Let $A$ be symmetric and positive
definite, in the block form of the definition of the Schur complement. Then $A_{11}$ is positive
definite, hence invertible, and the Schur complement $S$ is symmetric and positive definite.

In Lean: over `ℝ` or `ℂ`, with Hermitian in place of symmetric, so that `A₂₁ = A₁₂ᴴ`. Mathlib's
`PosDef` contains the Hermitian property, and `A₁₁` is invertible as its determinant is a unit. -/
@[book "thm:luc-schur-spd"]
theorem luc_schur_spd {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Finite n]
    {A₁₁ : Matrix m m 𝕜} {A₁₂ : Matrix m n 𝕜} {A₂₂ : Matrix n n 𝕜}
    (hA : (fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂).PosDef) :
    A₁₁.PosDef ∧ IsUnit A₁₁.det ∧ (lucSchur A₁₁ A₁₂ A₁₂ᴴ A₂₂).PosDef := by
  cases nonempty_fintype n
  have e : (fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂).submatrix Sum.inl Sum.inl = A₁₁ := by
    ext i j
    rfl
  have h11 : A₁₁.PosDef := by
    have := hA.submatrix Sum.inl_injective
    rwa [e] at this
  have hdet : IsUnit A₁₁.det := isUnit_iff_ne_zero.mpr h11.det_pos.ne'
  have : Invertible A₁₁ := invertibleOfIsUnitDet A₁₁ hdet
  refine ⟨h11, hdet, PosDef.of_dotProduct_mulVec_pos
    ((IsHermitian.fromBlocks₁₁ A₁₂ A₂₂ h11.1).mp hA.1) fun y hy => ?_⟩
  have hv : Sum.elim (-((A₁₁⁻¹ * A₁₂) *ᵥ y)) y ≠ 0 := by
    intro h0
    apply hy
    ext j
    simpa using congrFun h0 (Sum.inr j)
  have hpos := hA.dotProduct_mulVec_pos hv
  rwa [dotProduct_mulVec, schur_complement_eq₁₁ A₁₂ A₂₂ _ y h11.1, neg_add_cancel,
    dotProduct_zero, zero_add, ← dotProduct_mulVec] at hpos

/-- **LDLᵀ factorization.** An LDLᵀ factorization of a symmetric matrix $A$ is
$P A P^{\mathsf T} = L D L^{\mathsf T}$, where $P$ is a permutation matrix, $L$ is unit lower
triangular, and $D$ is symmetric and block diagonal with blocks of order 1 or 2. When $D$ has a
block of order 2 in rows $k$ and $k + 1$, the entry $l_{k + 1, k}$ of $L$ is 0.

In Lean: `P A Pᵀ` is `A.submatrix σ σ` for a permutation `σ`. That `D` is block diagonal with
blocks of order 1 or 2 says that `D` is tridiagonal and that no two consecutive entries below the
diagonal are nonzero; a nonzero entry `d_{k+1,k}` marks a block of order 2 in rows `k` and
`k + 1`. -/
@[book "def:luc-ldlt"]
def LucLDLT {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n))
    (L D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.submatrix σ σ = L * D * Lᵀ ∧ (∀ i j, i < j → L i j = 0) ∧ (∀ i, L i i = 1) ∧ Dᵀ = D ∧
    (∀ i j : Fin n, (j : ℕ) + 1 < i → D i j = 0) ∧
    (∀ i j k : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k → D j i = 0 ∨ D k j = 0) ∧
    ∀ i j : Fin n, (i : ℕ) + 1 = j → D j i ≠ 0 → L j i = 0

/-- The pivots of Bunch-Kaufman pivoting: `a_kk` of order 1, `a_rr` of order 1 after the
exchange of `k` and `r`, or the block of order 2 in the rows `k` and `r`. -/
inductive LucBKPivot
  /-- The pivot `a_kk` of order 1. -/
  | kk
  /-- The pivot `a_rr` of order 1, after the symmetric exchange of `k` and `r`. -/
  | rr
  /-- The pivot of order 2 with the rows `k` and `r`, after the exchange of `k + 1` and `r`. -/
  | two
  deriving DecidableEq

/-- **Bunch-Kaufman pivoting.** At step $k$ of the LDLᵀ factorization of a symmetric matrix, let
$\lambda$ be the largest absolute value of the entries below the diagonal in column $k$ of the
active block. Let $r$ be the row of such an entry. If $\lambda = 0$, the column is already
eliminated, and $a_{kk}$ is a pivot of order 1. Otherwise let $\sigma$ be the largest absolute
value of the entries off the diagonal in column $r$. Bunch-Kaufman pivoting takes:
1. the pivot $a_{kk}$ of order 1 if $\lvert a_{kk} \rvert \ge \alpha \lambda$;
2. else the pivot $a_{kk}$ of order 1 if $\lvert a_{kk} \rvert \sigma \ge \alpha \lambda^{2}$;
3. else the pivot $a_{rr}$ of order 1, after the symmetric exchange of $k$ and $r$, if
   $\lvert a_{rr} \rvert \ge \alpha \sigma$;
4. else the pivot $\begin{pmatrix} a_{kk} & a_{rk} \\ a_{rk} & a_{rr} \end{pmatrix}$ of order 2,
   after the symmetric exchange of $k + 1$ and $r$.

In Lean: the choice is a function of `α`, `a_kk`, `a_rr`, `λ` and `σ`, written `lam` and `sig`,
with values in `LucBKPivot`. -/
@[book "def:luc-bunch-kaufman"]
noncomputable def lucBKChoice (α akk arr lam sig : ℝ) : LucBKPivot :=
  if lam = 0 then .kk
  else if α * lam ≤ |akk| then .kk
  else if α * lam ^ 2 ≤ |akk| * sig then .kk
  else if α * sig ≤ |arr| then .rr
  else .two

/-- **Refinement with an inexact update.** Let $A$ be invertible, $Ax = b$, and let
$\lVert \cdot \rVert$ be an operator norm. Suppose that at each step the computed correction
satisfies $(A + E_k) d_k = r_k + f_k$, where $r_k = b - A x_k$ is the exact residual, and that the
computed update is $x_{k + 1} = x_k + d_k + g_k$. Suppose that for all $k$
$\lVert A^{-1} E_k \rVert \le \eta < \tfrac{1}{2}$, $\lVert A^{-1} f_k \rVert \le \varphi$,
$\lVert g_k \rVert \le \psi$. Then the errors $e_k = x_k - x$ satisfy
$\lVert e_{k + 1} \rVert \le \frac{\eta}{1 - \eta} \lVert e_k \rVert + \frac{\varphi}{1 - \eta}
+ \psi$ and $\limsup_{k \to \infty} \lVert e_k \rVert \le
\frac{\varphi + (1 - \eta) \psi}{1 - 2 \eta}$.

In Lean: `A` is a continuous linear map of a normed space with the left inverse `Ainv`, the norm
is the operator norm, and the sequences `x k`, `d k`, `E k`, `f k` and `g k` are indexed by
`k : ℕ`. The solution is `xs`. -/
@[book "thm:luc-mixed-refinement"]
theorem luc_mixed_refinement {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A Ainv : X →L[ℝ] X) (hAinv : ∀ y, Ainv (A y) = y) {xs b : X} (hb : A xs = b)
    (x d f g : ℕ → X) (E : ℕ → X →L[ℝ] X) {η φ ψ : ℝ} (hη0 : 0 ≤ η) (hη : η < 1 / 2)
    (hstep : ∀ k, (A + E k) (d k) = (b - A (x k)) + f k)
    (hupd : ∀ k, x (k + 1) = x k + d k + g k)
    (hE : ∀ k, ‖Ainv.comp (E k)‖ ≤ η) (hf : ∀ k, ‖Ainv (f k)‖ ≤ φ) (hg : ∀ k, ‖g k‖ ≤ ψ) :
    (∀ k, ‖x (k + 1) - xs‖ ≤ η / (1 - η) * ‖x k - xs‖ + φ / (1 - η) + ψ) ∧
      limsup (fun k => ‖x k - xs‖) atTop ≤ (φ + (1 - η) * ψ) / (1 - 2 * η) := by
  have hc : 0 < 1 - η := by linarith
  have hinv : (1 - η) * (1 - η)⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  have hstep' : ∀ k, ‖x (k + 1) - xs‖ ≤ η / (1 - η) * ‖x k - xs‖ + φ / (1 - η) + ψ := by
    intro k
    have hM : ∀ v, ‖Ainv (E k v)‖ ≤ η * ‖v‖ := fun v =>
      ((Ainv.comp (E k)).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hE k) (norm_nonneg v))
    have h1 := congrArg Ainv (hstep k)
    simp only [_root_.add_apply, map_add, map_sub, hAinv, ← hb] at h1
    have hd : d k = (xs - x k + Ainv (f k)) - Ainv (E k (d k)) := by
      calc d k = (d k + Ainv (E k (d k))) - Ainv (E k (d k)) := by abel
        _ = _ := by rw [h1]
    have he : x (k + 1) - xs = Ainv (f k) - Ainv (E k (d k)) + g k := by
      calc x (k + 1) - xs = (d k + Ainv (E k (d k))) - Ainv (E k (d k)) + x k + g k - xs := by
            rw [hupd k]; abel
        _ = (xs - x k + Ainv (f k)) - Ainv (E k (d k)) + x k + g k - xs := by rw [h1]
        _ = Ainv (f k) - Ainv (E k (d k)) + g k := by abel
    have hdb : ‖d k‖ ≤ ‖x k - xs‖ + φ + η * ‖d k‖ := by
      have e1 := norm_sub_le (xs - x k + Ainv (f k)) (Ainv (E k (d k)))
      have e2 := norm_add_le (xs - x k) (Ainv (f k))
      rw [norm_sub_rev] at e2
      calc ‖d k‖ = ‖(xs - x k + Ainv (f k)) - Ainv (E k (d k))‖ := congrArg norm hd
        _ ≤ _ := by linarith [hf k, hM (d k)]
    have heb : ‖x (k + 1) - xs‖ ≤ φ + η * ‖d k‖ + ψ := by
      have e1 := norm_add_le (Ainv (f k) - Ainv (E k (d k))) (g k)
      have e2 := norm_sub_le (Ainv (f k)) (Ainv (E k (d k)))
      rw [he]
      linarith [hf k, hM (d k), hg k]
    have hmain : (1 - η) * ‖x (k + 1) - xs‖ ≤ η * ‖x k - xs‖ + φ + (1 - η) * ψ := by
      have p1 := mul_le_mul_of_nonneg_left heb hc.le
      have p2 := mul_le_mul_of_nonneg_left hdb hη0
      nlinarith
    calc ‖x (k + 1) - xs‖ = (1 - η)⁻¹ * ((1 - η) * ‖x (k + 1) - xs‖) := by
          linear_combination (-‖x (k + 1) - xs‖) * hinv
      _ ≤ (1 - η)⁻¹ * (η * ‖x k - xs‖ + φ + (1 - η) * ψ) :=
          mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hc.le)
      _ = η / (1 - η) * ‖x k - xs‖ + φ / (1 - η) + ψ := by linear_combination ψ * hinv
  refine ⟨hstep', ?_⟩
  have hφ : 0 ≤ φ := (norm_nonneg _).trans (hf 0)
  have hψ : 0 ≤ ψ := (norm_nonneg _).trans (hg 0)
  have hq : (1 - 2 * η) * (1 - 2 * η)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hfix : η / (1 - η) * ((φ + (1 - η) * ψ) / (1 - 2 * η)) + (φ / (1 - η) + ψ) =
      (φ + (1 - η) * ψ) / (1 - 2 * η) := by
    linear_combination ((φ + (1 - η) * ψ) * (1 - 2 * η)⁻¹ - ψ) * hinv -
      (φ + (1 - η) * ψ) * (1 - η)⁻¹ * hq
  have hL0 : 0 ≤ (φ + (1 - η) * ψ) / (1 - 2 * η) :=
    div_nonneg (by nlinarith) (by linarith)
  have ha0 : 0 ≤ η / (1 - η) := div_nonneg hη0 hc.le
  have ha1 : η / (1 - η) < 1 := by
    rw [div_lt_one hc]
    linarith
  have hbound : ∀ k, ‖x k - xs‖ ≤
      (η / (1 - η)) ^ k * ‖x 0 - xs‖ + (φ + (1 - η) * ψ) / (1 - 2 * η) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      linarith
    | succ k ih =>
      calc ‖x (k + 1) - xs‖ ≤ η / (1 - η) * ‖x k - xs‖ + (φ / (1 - η) + ψ) := by
            have := hstep' k
            linarith
        _ ≤ η / (1 - η) * ((η / (1 - η)) ^ k * ‖x 0 - xs‖ +
              (φ + (1 - η) * ψ) / (1 - 2 * η)) + (φ / (1 - η) + ψ) := by
            have := mul_le_mul_of_nonneg_left ih ha0
            linarith
        _ = (η / (1 - η)) ^ (k + 1) * ‖x 0 - xs‖ + (φ + (1 - η) * ψ) / (1 - 2 * η) := by
            linear_combination hfix
  have ht : Tendsto (fun k => (η / (1 - η)) ^ k * ‖x 0 - xs‖) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).mul_const ‖x 0 - xs‖
    rwa [zero_mul] at this
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun k => norm_nonneg _) ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk
  linarith [hbound k]

end Math3.C3
