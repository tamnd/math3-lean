/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Block
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 4: QR factorization and least squares

This file states the chapter on orthogonal factorizations and the linear least squares problem.
It covers:

* the WY form of a product of Householder reflections and its compact form;
* Givens rotations;
* the backward error of a sequence of reflections;
* the augmented system and the Kahan matrix.

Not stated here: the cost of Householder QR, the safety of the computed rotation, the computed
reflection and its application, the backward stability of Householder QR and of least squares by
Householder QR, modified Gram-Schmidt as Householder QR, the loss of orthogonality of
Gram-Schmidt, the sensitivity of least squares, the spectrum of the augmented matrix, column
pivoting and its behaviour on the Kahan matrix. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Matrix

namespace Math3.C3

/-- **WY form.** Let $Q = H_1 H_2 \cdots H_b$ be a product of Householder reflections
$H_k = I - \beta_k v_k v_k^{\mathsf T}$ of order $m$. A WY representation of $Q$ is a pair of
$m \times b$ matrices $W$ and $Y$ with $Q = I - W Y^{\mathsf T}$. The compact WY form is
$Q = I - Y T Y^{\mathsf T}$ with $Y = [v_1 \; \cdots \; v_b]$ and $T$ upper triangular of order
$b$.

In Lean: `QrlWY Q W Y` says that `(W, Y)` is a WY representation of `Q`, for any square matrix
`Q`. The compact form is `QrlCompactWY`, just below. -/
@[book "def:qrl-wy"]
def QrlWY {m b : Type*} [Fintype b] [DecidableEq m] (Q : Matrix m m ℝ) (W Y : Matrix m b ℝ) :
    Prop :=
  Q = 1 - W * Yᵀ

/-- A compact WY form `Q = I - Y T Yᵀ` with `T` upper triangular. -/
def QrlCompactWY {m b : Type*} [Fintype b] [DecidableEq m] [LinearOrder b] (Q : Matrix m m ℝ)
    (Y : Matrix m b ℝ) (T : Matrix b b ℝ) : Prop :=
  Q = 1 - Y * T * Yᵀ ∧ ∀ i j, j < i → T i j = 0

/-- **The compact WY form.** Let $Y_1 = [v_1]$ and $T_1 = [\beta_1]$. For $k = 2, \dots, b$ let
$Y_k = [Y_{k - 1} \; v_k]$ and $T_k = \begin{pmatrix} T_{k - 1} & -\beta_k T_{k - 1}
Y_{k - 1}^{\mathsf T} v_k \\ 0 & \beta_k \end{pmatrix}$. Then
$H_1 \cdots H_k = I - Y_k T_k Y_k^{\mathsf T}$ for every $k$. If $v_k$ has zeros in its first
$k - 1$ entries and a 1 in entry $k$, as in Householder QR, then $Y_b$ is unit lower trapezoidal.

In Lean: the step from `k - 1` to `k`. If `I - Y T Yᵀ` is the product of the first reflections,
then multiplying by `H = I - β v vᵀ` gives the form with `[Y v]` and the new block matrix; the
column `v` is a matrix with one column, indexed by `Unit`.

Partial: The induction over `k` that starts from `Y_1` and `T_1`, and the shape of `Y_b`, are
left out. -/
@[book "prop:qrl-wy"]
theorem qrl_wy {m b : Type*} [Fintype m] [Fintype b] [DecidableEq m]
    (Y : Matrix m b ℝ) (T : Matrix b b ℝ) (v : Matrix m Unit ℝ) (β : ℝ) :
    (1 - Y * T * Yᵀ) * (1 - β • (v * vᵀ)) =
      1 - fromCols Y v * fromBlocks T (-(β • (T * Yᵀ * v))) 0 (β • 1) * (fromCols Y v)ᵀ := by
  rw [transpose_fromCols, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_zero, add_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc, smul_sub]
  abel

/-- **Givens rotation.** Let $1 \le i < k \le m$, and let $c$ and $s$ be real with
$c^{2} + s^{2} = 1$. The Givens rotation $G(i, k)$ is the identity matrix of order $m$ with the
entries in rows and columns $i$ and $k$ replaced by
$\begin{pmatrix} g_{ii} & g_{ik} \\ g_{ki} & g_{kk} \end{pmatrix} =
\begin{pmatrix} c & s \\ -s & c \end{pmatrix}$.

In Lean: the indices run over `Fin m`, and the conditions `i < k` and `c² + s² = 1` are
hypotheses of the results on `qrlGivens`, not part of the definition. -/
@[book "def:qrl-givens"]
def qrlGivens {m : ℕ} (i k : Fin m) (c s : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun p q =>
    if p = i ∧ q = i then c
    else if p = i ∧ q = k then s
    else if p = k ∧ q = i then -s
    else if p = k ∧ q = k then c
    else if p = q then 1 else 0

/-- The product `P_r ⋯ P_1` of the maps `P_1, …, P_r`, as one linear isometry. -/
def qrlComp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : ℕ → E ≃ₗᵢ[ℝ] E) :
    ℕ → E ≃ₗᵢ[ℝ] E
  | 0 => LinearIsometryEquiv.refl ℝ E
  | k + 1 => (qrlComp P k).trans (P (k + 1))

/-- **A sequence of reflections.** Let $P_1, \dots, P_r$ be exact reflections of order $m$, and
let $b_0 = b$ and $\hat{b}_k = P_k \hat{b}_{k - 1} + f_k$ with
$\lVert f_k \rVert_2 \le \tilde{\gamma}_m \lVert \hat{b}_{k - 1} \rVert_2$. Then
$\hat{b}_r = P_r \cdots P_1 (b + \Delta b)$ with
$\lVert \Delta b \rVert_2 \le \bigl( (1 + \tilde{\gamma}_m)^{r} - 1 \bigr) \lVert b \rVert_2 \le
\tilde{\gamma}_{rm} \lVert b \rVert_2$.

In Lean: the maps `P k` are any linear isometries of a real normed space, as reflections are,
`γ ≥ 0` stands for `γ̃_m`, and `b` is `bh 0`.

Partial: The last bound by `γ̃_{rm}` is left out, as the constant in `γ̃` is not fixed. -/
@[book "lem:qrl-sequence"]
theorem qrl_sequence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℕ → E ≃ₗᵢ[ℝ] E) (bh f : ℕ → E) {γ : ℝ} (hγ : 0 ≤ γ)
    (hstep : ∀ k, bh (k + 1) = P (k + 1) (bh k) + f (k + 1))
    (hf : ∀ k, ‖f (k + 1)‖ ≤ γ * ‖bh k‖) (r : ℕ) :
    ∃ Δb : E, bh r = qrlComp P r (bh 0 + Δb) ∧ ‖Δb‖ ≤ ((1 + γ) ^ r - 1) * ‖bh 0‖ := by
  induction r with
  | zero => exact ⟨0, by simp [qrlComp], by simp⟩
  | succ r ih =>
    obtain ⟨Δ, hΔ, hn⟩ := ih
    refine ⟨Δ + (qrlComp P (r + 1)).symm (f (r + 1)), ?_, ?_⟩
    · rw [hstep r, hΔ, ← add_assoc, map_add (qrlComp P (r + 1)),
        LinearIsometryEquiv.apply_symm_apply]
      rfl
    · have h1 := norm_add_le Δ ((qrlComp P (r + 1)).symm (f (r + 1)))
      rw [LinearIsometryEquiv.norm_map] at h1
      have h2 := hf r
      rw [hΔ, LinearIsometryEquiv.norm_map] at h2
      have h3 := mul_le_mul_of_nonneg_left (norm_add_le (bh 0) Δ) hγ
      have h4 := mul_le_mul_of_nonneg_left hn hγ
      rw [pow_succ]
      nlinarith [norm_nonneg (bh 0)]

/-- The augmented matrix `K_α = [α I, A; Aᵀ, 0]`. -/
def qrlAugmented {m n : ℕ} (α : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  fromBlocks (α • 1) A Aᵀ 0

/-- **The augmented system.** Let $A \in \mathbb{R}^{m \times n}$ and $\alpha > 0$. The augmented
system of the least squares problem for $A$ and $b$ is
$K_\alpha \begin{bmatrix} r / \alpha \\ x \end{bmatrix} = \begin{bmatrix} b \\ 0 \end{bmatrix}$,
with $K_\alpha = \begin{bmatrix} \alpha I_m & A \\ A^{\mathsf T} & 0 \end{bmatrix}$.

In Lean: `K_α` is `qrlAugmented α A`, and a vector of `ℝ^{m+n}` is a function on
`Fin m ⊕ Fin n`. -/
@[book "def:qrl-augmented-system"]
def QrlAugmentedSystem {m n : ℕ} (α : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b r : Fin m → ℝ)
    (x : Fin n → ℝ) : Prop :=
  qrlAugmented α A *ᵥ Sum.elim (α⁻¹ • r) x = Sum.elim b 0

/-- **The Kahan matrix.** Let $0 < \theta < \pi/2$, $s = \sin \theta$ and $c = \cos \theta$. The
Kahan matrix of order $n$ is $K_n(\theta) = \operatorname{diag}(1, s, \dots, s^{n - 1})$ times the
upper triangular matrix with 1 on the diagonal and $-c$ above it.

In Lean: the entry `(i, j)` is `s^i` times `1`, `-c` or `0` as `i = j`, `i < j` or `i > j`, with
the indices counted from `0`. The bounds on `θ` are hypotheses of the results on `qrlKahan`. -/
@[book "def:qrl-kahan-matrix"]
noncomputable def qrlKahan (n : ℕ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    Real.sin θ ^ (i : ℕ) * (if i = j then 1 else if i < j then -Real.cos θ else 0)

end Math3.C3
