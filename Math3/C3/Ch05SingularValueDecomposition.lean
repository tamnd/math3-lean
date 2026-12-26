/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Math3.C3.Ch01NormsConditioning
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 5: The Singular Value Decomposition in Computation

This file states the chapter on the singular value decomposition in computation. It covers:

* the Jordan-Wielandt matrix and its eigenvectors,
* bidiagonal matrices,
* the numerical rank,
* Tikhonov regularization and its form as a least squares problem,
* the total least squares problem.

Not stated here: the perturbation theorems of Weyl and Mirsky for singular values, Golub-Kahan
bidiagonalization, the implicit shifted step, the theorem of Demmel and Kahan, the error of the
truncated SVD, the randomized SVD, the discrete Picard condition, Tikhonov as a filter and the
solution of total least squares. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Finset Matrix

namespace Math3.C3

/-- **Jordan-Wielandt matrix.** The symmetric matrix of order $m + n$
$$ J(A) = \begin{pmatrix} 0 & A \\ A^{\mathsf T} & 0 \end{pmatrix} $$
has the eigenvalues $\pm \sigma_1, \dots, \pm \sigma_n$ and $m - n$ zeros. The eigenvectors for
$\pm \sigma_i$ are $(u_i, \pm v_i)/\sqrt{2}$, and those for the zeros are $(u_j, 0)$ for $j > n$,
with $u_j$ from the full SVD.

In Lean: `J(A)` is `fromBlocks 0 A Aᵀ 0` and is symmetric. If `A v = σ u` and `Aᵀ u = σ v`, then
`(u, v)` and `(u, -v)` are eigenvectors for `σ` and `-σ`, and if `Aᵀ u = 0`, then `(u, 0)` is an
eigenvector for 0. The factor `1/√2` only normalizes them.

Partial: The count of the eigenvalues with their multiplicities, from the full SVD, is left out. -/
@[book "prop:svdc-jordan-wielandt"]
theorem svdc_jordan_wielandt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (u : Fin m → ℝ)
    (v : Fin n → ℝ) (hv : A *ᵥ v = σ • u) (hu : Aᵀ *ᵥ u = σ • v) :
    (fromBlocks 0 A Aᵀ 0)ᵀ = fromBlocks 0 A Aᵀ 0 ∧
      fromBlocks 0 A Aᵀ 0 *ᵥ Sum.elim u v = σ • Sum.elim u v ∧
      fromBlocks 0 A Aᵀ 0 *ᵥ Sum.elim u (-v) = (-σ) • Sum.elim u (-v) ∧
      (Aᵀ *ᵥ u = 0 → fromBlocks 0 A Aᵀ 0 *ᵥ Sum.elim u 0 = 0) := by
  refine ⟨?_, ?_, ?_, fun h0 => ?_⟩
  · simp [fromBlocks_transpose]
  · rw [fromBlocks_mulVec]
    ext (i | i) <;> simp [hv, hu]
  · rw [fromBlocks_mulVec]
    ext (i | i) <;> simp [hv, hu, mulVec_neg]
  · rw [fromBlocks_mulVec]
    ext (i | i) <;> simp [h0]

/-- **Bidiagonal matrix.** A square matrix $B$ is upper bidiagonal if $b_{ij} = 0$ unless
$j = i$ or $j = i + 1$. We write $d_i = b_{ii}$ for the diagonal and $f_i = b_{i, i + 1}$ for the
superdiagonal. The matrix is unreduced if every $f_i$ is nonzero.

In Lean: `SvdcUpperBidiagonal B`, and `SvdcUnreducedBidiagonal B` for the unreduced case. -/
@[book "def:svdc-bidiagonal"]
def SvdcUpperBidiagonal {R : Type*} [Zero R] {n : ℕ} (B : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, B i j ≠ 0 → j = i ∨ (j : ℕ) = i + 1

/-- An upper bidiagonal matrix whose superdiagonal entries are all nonzero. -/
def SvdcUnreducedBidiagonal {R : Type*} [Zero R] {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    Prop :=
  SvdcUpperBidiagonal B ∧ ∀ i j : Fin n, (j : ℕ) = i + 1 → B i j ≠ 0

/-- **Numerical rank.** Let $A$ be a real $m \times n$ matrix with singular values
$\sigma_1 \ge \sigma_2 \ge \dots$, and let $\tau \ge 0$. The numerical rank of $A$ for the
tolerance $\tau$ is the number $\operatorname{rank}_\tau(A)$ of singular values with
$\sigma_i > \tau$.

In Lean: the singular values are `condSingularValues A` of Chapter 1, the square roots of the
eigenvalues of `Aᴴ A`. -/
@[book "def:svdc-numerical-rank"]
noncomputable def svdcNumericalRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ) : ℕ :=
  (univ.filter fun j => τ < condSingularValues A j).card

/-- The Tikhonov functional `‖A x - b‖² + λ² ‖x‖²`. -/
def svdcTikhonovFun {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b) + lam ^ 2 * (x ⬝ᵥ x)

/-- **Tikhonov regularization.** Let $A$ be a real $m \times n$ matrix, $b \in \mathbb R^{m}$ and
$\lambda > 0$. In Tikhonov regularization the solution $x_\lambda$ minimizes
$$ \lVert A x - b \rVert_2^{2} + \lambda^{2} \lVert x \rVert_2^{2} . $$
The number $\lambda$ is the regularization parameter.

In Lean: `SvdcTikhonov A b lam x` says that `x` minimizes `svdcTikhonovFun A b lam`. -/
@[book "def:svdc-tikhonov"]
def SvdcTikhonov {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ)
    (x : Fin n → ℝ) : Prop :=
  ∀ y, svdcTikhonovFun A b lam x ≤ svdcTikhonovFun A b lam y

theorem svdc_self_dot_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem svdc_tikhonov_expand {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (lam : ℝ) (x h : Fin n → ℝ) :
    svdcTikhonovFun A b lam (x + h) = svdcTikhonovFun A b lam x +
      2 * (h ⬝ᵥ ((Aᵀ * A + lam ^ 2 • 1) *ᵥ x - Aᵀ *ᵥ b)) +
      ((A *ᵥ h) ⬝ᵥ (A *ᵥ h) + lam ^ 2 * (h ⬝ᵥ h)) := by
  have e1 : h ⬝ᵥ ((Aᵀ * A + lam ^ 2 • 1) *ᵥ x - Aᵀ *ᵥ b) =
      (A *ᵥ h) ⬝ᵥ (A *ᵥ x - b) + lam ^ 2 * (h ⬝ᵥ x) := by
    rw [add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec h Aᵀ b, vecMul_transpose,
      dotProduct_smul, smul_eq_mul, dotProduct_sub]
    ring
  have hr : A *ᵥ (x + h) - b = (A *ᵥ x - b) + A *ᵥ h := by
    rw [mulVec_add]
    abel
  unfold svdcTikhonovFun
  rw [hr, e1]
  simp only [add_dotProduct, dotProduct_add]
  rw [dotProduct_comm (A *ᵥ x - b) (A *ᵥ h), dotProduct_comm x h]
  ring

/-- **Tikhonov as least squares.** For $\lambda > 0$, $x_\lambda$ is the unique least squares
solution of
$$ \min_x \, \Bigl\lVert \begin{pmatrix} A \\ \lambda I \end{pmatrix} x - \begin{pmatrix} b \\ 0
\end{pmatrix} \Bigr\rVert_2 , $$
and it solves $(A^{\mathsf T} A + \lambda^{2} I) x = A^{\mathsf T} b$.

In Lean: the squared residual of the stacked system is the Tikhonov functional, a vector
minimizes it exactly when it solves the normal equations, and two minimizers are equal. -/
@[book "prop:svdc-tikhonov-stacked"]
theorem svdc_tikhonov_stacked {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (∀ x, (fromRows A (lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x - Sum.elim b 0) ⬝ᵥ
        (fromRows A (lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x - Sum.elim b 0) =
        svdcTikhonovFun A b lam x) ∧
      (∀ x, SvdcTikhonov A b lam x ↔ (Aᵀ * A + lam ^ 2 • 1) *ᵥ x = Aᵀ *ᵥ b) ∧
      (∀ x y, SvdcTikhonov A b lam x → SvdcTikhonov A b lam y → x = y) := by
  have key : ∀ G C : ℝ, 0 ≤ G → 0 ≤ C → (∀ ε : ℝ, 0 ≤ -2 * ε * G + ε ^ 2 * C) → G = 0 := by
    intro G C hG hC step
    by_contra hne
    have hGp : 0 < G := lt_of_le_of_ne hG (Ne.symm hne)
    have hC1 : 0 < C + 1 := by linarith
    have hε : 0 < G / (C + 1) := div_pos hGp hC1
    have h3 : 0 ≤ G / (C + 1) * (-2 * G + G / (C + 1) * C) :=
      calc 0 ≤ -2 * (G / (C + 1)) * G + (G / (C + 1)) ^ 2 * C := step (G / (C + 1))
        _ = G / (C + 1) * (-2 * G + G / (C + 1) * C) := by ring
    have h4 : 0 ≤ -2 * G + G / (C + 1) * C := by
      by_contra hneg
      push Not at hneg
      nlinarith [mul_pos hε (neg_pos.mpr hneg)]
    have h5 : G / (C + 1) * C < G := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hC1]
      nlinarith
    linarith
  have hnorm : ∀ x, SvdcTikhonov A b lam x → (Aᵀ * A + lam ^ 2 • 1) *ᵥ x = Aᵀ *ᵥ b := by
    intro x hx
    obtain ⟨g, hg⟩ : ∃ g, g = (Aᵀ * A + lam ^ 2 • 1) *ᵥ x - Aᵀ *ᵥ b := ⟨_, rfl⟩
    have hG0 : g ⬝ᵥ g = 0 := by
      refine key _ ((A *ᵥ g) ⬝ᵥ (A *ᵥ g) + lam ^ 2 * (g ⬝ᵥ g)) (svdc_self_dot_nonneg g)
        (add_nonneg (svdc_self_dot_nonneg _) (mul_nonneg (sq_nonneg _)
          (svdc_self_dot_nonneg g))) fun ε => ?_
      have h1 := hx (x + (-ε) • g)
      rw [svdc_tikhonov_expand, ← hg] at h1
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1
      nlinarith [h1]
    have : g = 0 := dotProduct_self_eq_zero.mp hG0
    rw [hg] at this
    exact sub_eq_zero.mp this
  have hmin : ∀ x, (Aᵀ * A + lam ^ 2 • 1) *ᵥ x = Aᵀ *ᵥ b →
      ∀ h, svdcTikhonovFun A b lam (x + h) =
        svdcTikhonovFun A b lam x + ((A *ᵥ h) ⬝ᵥ (A *ᵥ h) + lam ^ 2 * (h ⬝ᵥ h)) := by
    intro x hx h
    rw [svdc_tikhonov_expand, hx, sub_self, dotProduct_zero, mul_zero, add_zero]
  refine ⟨fun x => ?_, fun x => ⟨hnorm x, fun hx y => ?_⟩, fun x y hx hy => ?_⟩
  · simp only [dotProduct, Fintype.sum_sum_type, fromRows_mulVec, Pi.sub_apply, Sum.elim_inl,
      Sum.elim_inr, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero,
      svdcTikhonovFun, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · have e := hmin x hx (y - x)
    rw [add_sub_cancel] at e
    rw [e]
    have := svdc_self_dot_nonneg (A *ᵥ (y - x))
    have := mul_nonneg (sq_nonneg lam) (svdc_self_dot_nonneg (y - x))
    linarith
  · have e := hmin x (hnorm x hx) (y - x)
    rw [add_sub_cancel] at e
    have hle := hy x
    have h1 := svdc_self_dot_nonneg (A *ᵥ (y - x))
    have h2 : lam ^ 2 * ((y - x) ⬝ᵥ (y - x)) = 0 := by
      have := mul_nonneg (sq_nonneg lam) (svdc_self_dot_nonneg (y - x))
      linarith
    have h3 : (y - x) ⬝ᵥ (y - x) = 0 :=
      (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hlam.ne')
    exact (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h3)).symm

/-- **Total least squares.** Let $A$ be a real $m \times n$ matrix with $m > n$, and
$b \in \mathbb R^{m}$. The total least squares problem is
$$ \min \bigl\lVert [\Delta A, \; \Delta b] \bigr\rVert_F \quad \text{subject to} \quad
(A + \Delta A) x = b + \Delta b . $$
A vector $x$ that solves the constraint with a minimal correction is a total least squares
solution $x_{\mathrm{TLS}}$.

In Lean: `SvdcTLS A b x` says that some correction with `(A + ΔA) x = b + Δb` has the least
squared Frobenius norm among all corrections for all vectors. -/
@[book "def:svdc-tls"]
def SvdcTLS {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ (ΔA : Matrix (Fin m) (Fin n) ℝ) (Δb : Fin m → ℝ), (A + ΔA) *ᵥ x = b + Δb ∧
    ∀ (x' : Fin n → ℝ) (ΔA' : Matrix (Fin m) (Fin n) ℝ) (Δb' : Fin m → ℝ),
      (A + ΔA') *ᵥ x' = b + Δb' →
      (∑ i, ∑ j, ΔA i j ^ 2) + ∑ i, Δb i ^ 2 ≤ (∑ i, ∑ j, ΔA' i j ^ 2) + ∑ i, Δb' i ^ 2

end Math3.C3
