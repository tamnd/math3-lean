/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Math3.C3.Ch09ClassicalIteration
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 13: preconditioning

This file states the chapter on preconditioning. It covers:

* left, right and split preconditioning;
* spectral equivalence and the bound it gives on the eigenvalues and the condition number;
* incomplete LU on a pattern;
* the Neumann series preconditioner;
* the factor of the SSOR preconditioner;
* the sparse approximate inverse;
* the three eigenvalues of the block diagonal preconditioner of a saddle point matrix.

Not stated here: what PCG minimizes, what GMRES minimizes with left and right preconditioning,
flexible GMRES, the theorem of van der Sluis, the theorem of Meijerink and van der Vorst, the
level of fill, the theorem of Gustafsson, and the column problems of SPAI. The handbook gives
the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Matrix

namespace Math3.C3

/-- **Left, right and split preconditioning.** Let $A$ and $M = M_1 M_2$ be invertible. Left
preconditioning applies a Krylov method to $M^{-1} A x = M^{-1} b$. Right preconditioning applies
it to $A M^{-1} u = b$ and returns $x = M^{-1} u$. Split preconditioning applies it to
$M_1^{-1} A M_2^{-1} u = M_1^{-1} b$ and returns $x = M_2^{-1} u$.

In Lean: `pcdSplitSystem M₁ M₂ A b` is the matrix and the right side of the split system. Left
preconditioning is the case `M₁ = M`, `M₂ = 1`, and right preconditioning the case `M₁ = 1`,
`M₂ = M`. That `x = M₂⁻¹ u` solves `A x = b` is `pcd_split_solution`, just below. -/
@[book "def:pcd-split"]
noncomputable def pcdSplitSystem {n : Type*} [Fintype n] [DecidableEq n]
    (M₁ M₂ A : Matrix n n ℝ) (b : n → ℝ) : Matrix n n ℝ × (n → ℝ) :=
  (M₁⁻¹ * A * M₂⁻¹, M₁⁻¹ *ᵥ b)

/-- The solution `u` of the split system gives the solution `x = M₂⁻¹ u` of `A x = b`. -/
theorem pcd_split_solution {n : Type*} [Fintype n] [DecidableEq n] (M₁ M₂ A : Matrix n n ℝ)
    (b u : n → ℝ) (h1 : IsUnit M₁.det)
    (hu : (pcdSplitSystem M₁ M₂ A b).1 *ᵥ u = (pcdSplitSystem M₁ M₂ A b).2) :
    A *ᵥ (M₂⁻¹ *ᵥ u) = b := by
  simp only [pcdSplitSystem] at hu
  have e : M₁ * (M₁⁻¹ * A * M₂⁻¹) = A * M₂⁻¹ := by
    rw [Matrix.mul_assoc M₁⁻¹, ← Matrix.mul_assoc M₁, mul_nonsing_inv _ h1, Matrix.one_mul]
  have h' := congrArg (fun v => M₁ *ᵥ v) hu
  simp only [mulVec_mulVec, e, mul_nonsing_inv _ h1, one_mulVec] at h'
  rw [mulVec_mulVec]
  exact h'

/-- **Spectral equivalence.** Let $A$ and $M$ be symmetric positive definite of order $n$. They
are spectrally equivalent with constants $0 < c_1 \le c_2$ if
$$ c_1 \, x^{\mathsf T} M x \le x^{\mathsf T} A x \le c_2 \, x^{\mathsf T} M x \quad
\text{for all } x \in \mathbb{R}^{n} . $$

In Lean: symmetric positive definite means `Aᵀ = A` and `xᵀ A x > 0` for `x ≠ 0`. -/
@[book "def:pcd-spectral-equivalence"]
def PcdSpectrallyEquivalent {n : Type*} [Fintype n] (A M : Matrix n n ℝ) (c₁ c₂ : ℝ) : Prop :=
  Aᵀ = A ∧ (∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) ∧ Mᵀ = M ∧
    (∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ x : n → ℝ, c₁ * (x ⬝ᵥ M *ᵥ x) ≤ x ⬝ᵥ A *ᵥ x ∧ x ⬝ᵥ A *ᵥ x ≤ c₂ * (x ⬝ᵥ M *ᵥ x)

/-- **Equivalence bounds the condition number.** If $A$ and $M$ are spectrally equivalent with
the constants $c_1$ and $c_2$, then every eigenvalue of $M^{-1} A$ lies in $[c_1, c_2]$, and
$\kappa(M^{-1} A) \le c_2 / c_1$. The best constants are $c_1 = \lambda_{\min}(M^{-1} A)$ and
$c_2 = \lambda_{\max}(M^{-1} A)$.

In Lean: the first part takes a real eigenvalue `l` with a real eigenvector `v`. The second part
gives `l / μ ≤ c₂ / c₁` for any two such eigenvalues, so also for the largest and the smallest one,
whose quotient is `κ(M⁻¹A)`.

Partial: That all the eigenvalues of `M⁻¹A` are real is not proved here, and the statement on the
best constants is not given. -/
@[book "thm:pcd-equivalence"]
theorem pcd_equivalence {n : Type*} [Fintype n] [DecidableEq n] {A M : Matrix n n ℝ}
    {c₁ c₂ : ℝ} (h : PcdSpectrallyEquivalent A M c₁ c₂) :
    (∀ (l : ℝ) (v : n → ℝ), v ≠ 0 → (M⁻¹ * A) *ᵥ v = l • v → c₁ ≤ l ∧ l ≤ c₂) ∧
    ∀ (l μ : ℝ) (v w : n → ℝ), v ≠ 0 → w ≠ 0 → (M⁻¹ * A) *ᵥ v = l • v →
      (M⁻¹ * A) *ᵥ w = μ • w → l / μ ≤ c₂ / c₁ := by
  obtain ⟨-, -, -, hMpos, hc1, hc12, hx⟩ := h
  have hMu : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hq := hMpos v hv
    rw [hMv, dotProduct_zero] at hq
    exact lt_irrefl 0 hq
  have eig : ∀ (l : ℝ) (v : n → ℝ), v ≠ 0 → (M⁻¹ * A) *ᵥ v = l • v → c₁ ≤ l ∧ l ≤ c₂ := by
    intro l v hv hl
    have hAv : A *ᵥ v = l • (M *ᵥ v) := by
      have h' := congrArg (fun w => M *ᵥ w) hl
      simp only [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hMu, Matrix.one_mul,
        mulVec_smul] at h'
      exact h'
    have hq := hMpos v hv
    obtain ⟨h1, h2⟩ := hx v
    rw [hAv, dotProduct_smul, smul_eq_mul] at h1 h2
    exact ⟨le_of_mul_le_mul_right h1 hq, le_of_mul_le_mul_right h2 hq⟩
  refine ⟨eig, ?_⟩
  intro l μ v w hv hw hl hμ
  obtain ⟨-, hl2⟩ := eig l v hv hl
  obtain ⟨hμ1, -⟩ := eig μ w hw hμ
  have hμpos : 0 < μ := lt_of_lt_of_le hc1 hμ1
  rw [div_le_iff₀ hμpos]
  have hc : c₂ ≤ c₂ / c₁ * μ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc1]
    exact mul_le_mul_of_nonneg_left hμ1 (by linarith)
  linarith

/-- **Incomplete LU on a pattern.** Let $\mathcal{S}$ be a set of positions $(i, j)$ that
contains the diagonal. An incomplete LU factorization of $A$ on $\mathcal{S}$ is a unit lower
triangular $L$ and an upper triangular $U$ with $l_{ij} = u_{ij} = 0$ for
$(i, j) \notin \mathcal{S}$ and $(L U)_{ij} = a_{ij}$ for $(i, j) \in \mathcal{S}$. For
$\mathcal{S}$ the pattern of $A$ with the diagonal it is called ILU(0).

In Lean: the indices are ordered, and the pattern of ILU(0) is `pcdIlu0Pattern A`, just below. -/
@[book "def:pcd-ilu0"]
def PcdIncompleteLU {n : Type*} [Fintype n] [LinearOrder n] (S : Set (n × n))
    (A L U : Matrix n n ℝ) : Prop :=
  (∀ i, (i, i) ∈ S) ∧ (∀ i, L i i = 1) ∧ (∀ i j, i < j → L i j = 0) ∧
    (∀ i j, j < i → U i j = 0) ∧ (∀ i j, (i, j) ∉ S → L i j = 0 ∧ U i j = 0) ∧
      ∀ i j, (i, j) ∈ S → (L * U) i j = A i j

/-- The pattern of `A` with the diagonal, the pattern of ILU(0). -/
def pcdIlu0Pattern {n : Type*} (A : Matrix n n ℝ) : Set (n × n) :=
  {p | A p.1 p.2 ≠ 0 ∨ p.1 = p.2}

/-- **Neumann series preconditioner.** Let $A = I - B$ with $\rho(B) < 1$, and
$p_k(A) = I + B + \dots + B^{k - 1}$, a polynomial of degree $k - 1$ in $A$. Then
$p_k(A) A = I - B^{k}$. Its eigenvalues are $1 - \mu^{k}$ for the eigenvalues $\mu$ of $B$, and
they lie in the disc of radius $\rho(B)^{k}$ about 1.

In Lean: the matrices are complex. The second part takes an eigenvalue `μ` of `B` with an
eigenvector `v`, and gives the eigenvalue `1 - μ ^ k` of `I - B^k` with its distance `|μ|^k` to
`1`, which is at most `ρ(B)^k`.

Partial: That every eigenvalue of `I - B^k` has this form is left out, and the spectral radius is
not used. -/
@[book "prop:pcd-neumann"]
theorem pcd_neumann {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (k : ℕ) :
    (∑ j ∈ Finset.range k, B ^ j) * (1 - B) = 1 - B ^ k ∧
    ∀ (μ : ℂ) (v : n → ℂ), B *ᵥ v = μ • v →
      (1 - B ^ k) *ᵥ v = (1 - μ ^ k) • v ∧ ‖(1 - μ ^ k) - 1‖ = ‖μ‖ ^ k := by
  refine ⟨geom_sum_mul_neg B k, fun μ v hv => ?_⟩
  have hpow : ∀ j : ℕ, (B ^ j) *ᵥ v = μ ^ j • v := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul]
    | succ j ih =>
      rw [pow_succ B j, ← mulVec_mulVec, hv, mulVec_smul, ih, smul_smul, ← pow_succ' μ j]
  refine ⟨?_, ?_⟩
  · rw [sub_mulVec, one_mulVec, hpow, sub_smul, one_smul]
  · rw [sub_sub_cancel_left, norm_neg, norm_pow]

/-- The factor `Ľ = (D - ω L) D^(-1/2) / √(ω (2 - ω))` of the SSOR matrix. -/
noncomputable def pcdSsorFactor {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (ω : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 / √(ω * (2 - ω))) • ((citD A - ω • citL A) * diagonal fun i => 1 / √(A i i))

/-- **The SSOR preconditioner.** Let $A = D - L - L^{\mathsf T}$ be symmetric positive definite,
with $D$ diagonal and $L$ strictly lower triangular, and $0 < \omega < 2$. Let
$$ \check{L} = \frac{1}{\sqrt{\omega (2 - \omega)}} (D - \omega L) D^{-1/2} . $$
Then the SSOR matrix $M$ of @prop:cit-ssor-split equals $\check{L} \check{L}^{\mathsf T}$, and
$\check{L}$ is lower triangular with a positive diagonal and the pattern of the lower triangle of
$A$. A solve with $M$ is two triangular solves with no factorization.

In Lean: `citSsorM A ω` is the SSOR matrix `M` and `pcdSsorFactor A ω` is `Ľ`. The theorem gives
`M = Ľ Ľᵀ`, the zeros above the diagonal, the positive diagonal, and a zero of `Ľ` below the
diagonal wherever `A` has a zero.

Partial: The last sentence, on the cost of a solve, is left out. -/
@[book "prop:pcd-ssor-symmetric"]
theorem pcd_ssor_symmetric {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) {ω : ℝ}
    (hω0 : 0 < ω) (hω2 : ω < 2) :
    citSsorM A ω = pcdSsorFactor A ω * (pcdSsorFactor A ω)ᵀ ∧
      (∀ i j, i < j → pcdSsorFactor A ω i j = 0) ∧ (∀ i, 0 < pcdSsorFactor A ω i i) ∧
        ∀ i j, j < i → A i j = 0 → pcdSsorFactor A ω i j = 0 := by
  have hd : ∀ i, 0 < A i i := fun i => hA.diag_pos
  have ht : 0 < ω * (2 - ω) := mul_pos hω0 (by linarith)
  have hEE : (diagonal fun i => 1 / √(A i i)) * (diagonal fun i => 1 / √(A i i)) =
      (citD A)⁻¹ := by
    symm
    refine Matrix.inv_eq_left_inv ?_
    rw [citD, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (hd i).le, one_div_mul_cancel (hd i).ne']
  have hcc : 1 / √(ω * (2 - ω)) * (1 / √(ω * (2 - ω))) = 1 / (ω * (2 - ω)) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt ht.le]
  have hDt : (citD A)ᵀ = citD A := by rw [citD, diagonal_transpose]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [citSsorM, ← hEE, ← hcc, pcdSsorFactor]
    simp only [transpose_smul, transpose_mul, transpose_sub, hDt, diagonal_transpose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  · intro i j hij
    simp [pcdSsorFactor, mul_diagonal, citD, citL, diagonal_apply_ne _ hij.ne,
      not_lt.2 hij.le]
  · intro i
    have h : pcdSsorFactor A ω i i = 1 / √(ω * (2 - ω)) * (A i i * (1 / √(A i i))) := by
      simp [pcdSsorFactor, mul_diagonal, citD, citL]
    rw [h]
    exact mul_pos (one_div_pos.2 (Real.sqrt_pos.2 ht))
      (mul_pos (hd i) (one_div_pos.2 (Real.sqrt_pos.2 (hd i))))
  · intro i j hji h0
    simp [pcdSsorFactor, mul_diagonal, citD, citL, diagonal_apply_ne _ hji.ne', hji, h0]

/-- **Sparse approximate inverse.** Let $J$ be a set of positions. The sparse approximate inverse
of $A$ on $J$, SPAI, is the matrix $M$ that minimizes $\lVert A M - I \rVert_F$ over all $M$ with
$m_{ij} = 0$ for $(i, j) \notin J$.

In Lean: `PcdSpai J A M` says that `M` has its pattern in `J` and minimizes the square of the
Frobenius norm, the sum of the squares of the entries of `A M - I`. -/
@[book "def:pcd-spai"]
def PcdSpai {n : Type*} [Fintype n] [DecidableEq n] (J : Set (n × n)) (A M : Matrix n n ℝ) :
    Prop :=
  (∀ i j, (i, j) ∉ J → M i j = 0) ∧
    ∀ M' : Matrix n n ℝ, (∀ i j, (i, j) ∉ J → M' i j = 0) →
      ∑ i, ∑ j, ((A * M - 1) i j) ^ 2 ≤ ∑ i, ∑ j, ((A * M' - 1) i j) ^ 2

/-- Subtraction of two block matrices is done block by block. -/
theorem pcd_fromBlocks_sub {n m : Type*} (A A' : Matrix n n ℝ) (B B' : Matrix n m ℝ)
    (C C' : Matrix m n ℝ) (D D' : Matrix m m ℝ) :
    fromBlocks A B C D - fromBlocks A' B' C' D' =
      fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext i j; rcases i with ⟨⟩ <;> rcases j with ⟨⟩ <;> rfl

/-- The block computation behind `pcd_saddle_three`: if `G F = I`, then the matrix
`T = [[I, F], [G, 0]]` satisfies `(T - I)(T² - T - I) = 0`. -/
theorem pcd_block_aux {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (F : Matrix n m ℝ) (G : Matrix m n ℝ) (hGF : G * F = 1) :
    (fromBlocks 1 F G 0 - 1) * (fromBlocks 1 F G 0 ^ 2 - fromBlocks 1 F G 0 - 1) = 0 := by
  rw [← fromBlocks_one, sq, fromBlocks_multiply, pcd_fromBlocks_sub, pcd_fromBlocks_sub,
    pcd_fromBlocks_sub, fromBlocks_multiply]
  simp [Matrix.mul_sub, ← Matrix.mul_assoc, hGF]

/-- If `(T - I)(T² - T - I) = 0`, then every real eigenvalue of `T` with a real eigenvector is
`1`, `(1 + √5)/2` or `(1 - √5)/2`. -/
theorem pcd_eig_of_cubic {N : Type*} [Fintype N] [DecidableEq N] (T : Matrix N N ℝ)
    (hq : (T - 1) * (T ^ 2 - T - 1) = 0) (l : ℝ) (v : N → ℝ) (hv : v ≠ 0)
    (hTv : T *ᵥ v = l • v) : l = 1 ∨ l = (1 + √5) / 2 ∨ l = (1 - √5) / 2 := by
  have h1 : (T ^ 2 - T - 1) *ᵥ v = (l ^ 2 - l - 1) • v := by
    rw [sub_mulVec, sub_mulVec, one_mulVec, sq T, ← mulVec_mulVec, hTv, mulVec_smul, hTv]
    module
  have h2 : ((T - 1) * (T ^ 2 - T - 1)) *ᵥ v = ((l - 1) * (l ^ 2 - l - 1)) • v := by
    rw [← mulVec_mulVec, h1, mulVec_smul, sub_mulVec, one_mulVec, hTv]
    module
  rw [hq, zero_mulVec] at h2
  have hc : (l - 1) * (l ^ 2 - l - 1) = 0 := (smul_eq_zero.1 h2.symm).resolve_right hv
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hf : (l - 1) * ((l - (1 + √5) / 2) * (l - (1 - √5) / 2)) = 0 := by
    linear_combination hc - (l - 1) / 4 * h5
  rcases mul_eq_zero.1 hf with h | h
  · exact Or.inl (by linarith)
  · rcases mul_eq_zero.1 h with h' | h'
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))

/-- **Three eigenvalues.** Let $K = \begin{pmatrix} A & B^{\mathsf T} \\ B & 0 \end{pmatrix}$ and
$P = \operatorname{diag}(A, S)$ with $S = B A^{-1} B^{\mathsf T}$. Then $P^{-1} K$ is
diagonalizable with the eigenvalues 1 of multiplicity $n - m$ and $(1 + \sqrt{5})/2$ and
$(1 - \sqrt{5})/2$, each of multiplicity $m$. So $q(P^{-1} K) = 0$ for
$q(\lambda) = (\lambda - 1)(\lambda^{2} - \lambda - 1)$.

In Lean: `A` and `S` are invertible. The first part is `q(P⁻¹K) = 0`. The second part says that
every real eigenvalue of `P⁻¹K` with a real eigenvector is `1`, `(1 + √5)/2` or `(1 - √5)/2`.

Partial: That `P⁻¹K` is diagonalizable and the multiplicities of the three eigenvalues are not
proved here. -/
@[book "thm:pcd-saddle-three"]
theorem pcd_saddle_three {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (S : Matrix m m ℝ) (hSdef : S = B * A⁻¹ * Bᵀ)
    (hA : IsUnit A.det) (hS : IsUnit S.det) :
    ((fromBlocks A 0 0 S)⁻¹ * fromBlocks A Bᵀ B 0 - 1) *
      (((fromBlocks A 0 0 S)⁻¹ * fromBlocks A Bᵀ B 0) ^ 2 -
        (fromBlocks A 0 0 S)⁻¹ * fromBlocks A Bᵀ B 0 - 1) = 0 ∧
    ∀ (l : ℝ) (v : n ⊕ m → ℝ), v ≠ 0 → ((fromBlocks A 0 0 S)⁻¹ * fromBlocks A Bᵀ B 0) *ᵥ v = l • v →
      l = 1 ∨ l = (1 + √5) / 2 ∨ l = (1 - √5) / 2 := by
  have hPinv : (fromBlocks A 0 0 S)⁻¹ = fromBlocks A⁻¹ 0 0 S⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [fromBlocks_multiply]
    simp [nonsing_inv_mul _ hA, nonsing_inv_mul _ hS]
  have hGF : (S⁻¹ * B) * (A⁻¹ * Bᵀ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, ← hSdef, nonsing_inv_mul _ hS]
  have hT : (fromBlocks A 0 0 S)⁻¹ * fromBlocks A Bᵀ B 0 =
      fromBlocks 1 (A⁻¹ * Bᵀ) (S⁻¹ * B) 0 := by
    rw [hPinv, fromBlocks_multiply]
    simp [nonsing_inv_mul _ hA]
  have hq := pcd_block_aux _ _ hGF
  rw [hT]
  exact ⟨hq, fun l v hv hl => pcd_eig_of_cubic _ hq l v hv hl⟩

end Math3.C3
