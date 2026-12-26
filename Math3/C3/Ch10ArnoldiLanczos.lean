/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Module
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 10: the Arnoldi and Lanczos processes

This file states the chapter on Krylov subspaces and the Arnoldi and Lanczos processes. It covers:

* the Rayleigh-Ritz procedure on a subspace with an orthonormal basis;
* the residual of a Ritz pair from the Arnoldi relation;
* the Lanczos process and its three-term relation.

Not stated here: the Arnoldi relation and the orthonormality of the Arnoldi vectors, breakdown,
the optimality of the characteristic polynomial of `H_k`, the Lanczos recurrence for a symmetric
matrix, Gauss quadrature, the interlacing of Ritz values, the theorems of Kaniel and Paige and of
Paige, and implicit restarts. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Matrix

namespace Math3.C3

/-- **Rayleigh-Ritz procedure.** Let $\mathcal{K}$ be a subspace of $\mathbb{R}^{n}$ of dimension
$k$ with an orthonormal basis, the columns of $V$. The Rayleigh-Ritz procedure finds the pairs
$(\theta, y)$ with $y \in \mathcal{K}$, $y \ne 0$ and $A y - \theta y \perp \mathcal{K}$. With
$y = V s$ the condition reads $V^{\mathsf T} A V s = \theta s$, so $\theta$ is an eigenvalue of
the $k \times k$ matrix $V^{\mathsf T} A V$ and $s$ is an eigenvector. Each such $\theta$ is a
Ritz value of $A$ for $\mathcal{K}$, and $y$ is a Ritz vector.

In Lean: `ArnRitzPair A V θ y` says that `y` is in the range of `V`, `y ≠ 0` and `Vᵀ (A y - θ y)
= 0`, which is `A y - θ y ⊥ 𝒦` for `𝒦` the span of the columns of `V`. The second sentence is
`arn_ritz_iff`, just below, for `Vᵀ V = I`. -/
@[book "def:arn-ritz"]
def ArnRitzPair {n k : Type*} [Fintype n] [Fintype k] (A : Matrix n n ℝ) (V : Matrix n k ℝ) (θ : ℝ)
    (y : n → ℝ) : Prop :=
  (∃ s, y = V *ᵥ s) ∧ y ≠ 0 ∧ Vᵀ *ᵥ (A *ᵥ y - θ • y) = 0

/-- With orthonormal columns, `(θ, V s)` is a Ritz pair if and only if `s` is an eigenvector of
`Vᵀ A V` for `θ`. -/
theorem arn_ritz_iff {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ}
    {V : Matrix n k ℝ} (hV : Vᵀ * V = 1) (θ : ℝ) (s : k → ℝ) :
    ArnRitzPair A V θ (V *ᵥ s) ↔ s ≠ 0 ∧ (Vᵀ * A * V) *ᵥ s = θ • s := by
  have key : Vᵀ *ᵥ (A *ᵥ (V *ᵥ s) - θ • V *ᵥ s) = (Vᵀ * A * V) *ᵥ s - θ • s := by
    simp only [mulVec_sub, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc, hV, one_mulVec]
  have hinj : V *ᵥ s = 0 → s = 0 := fun h0 => by
    have := congrArg (Vᵀ *ᵥ ·) h0
    simpa [mulVec_mulVec, hV] using this
  constructor
  · rintro ⟨-, hy, h⟩
    refine ⟨fun hs => hy (by rw [hs, mulVec_zero]), ?_⟩
    rw [key] at h
    exact sub_eq_zero.mp h
  · rintro ⟨hs, h⟩
    refine ⟨⟨s, rfl⟩, fun h0 => hs (hinj h0), ?_⟩
    rw [key, h, sub_self]

/-- `vecMulVec v eₗ` applied to `s` is `s l • v`. -/
theorem arn_vecMulVec_single {n k : Type*} [Fintype k] [DecidableEq k] (v : n → ℝ) (l : k)
    (s : k → ℝ) : vecMulVec v (Pi.single l 1) *ᵥ s = s l • v := by
  ext i
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single l]
  · simp [vecMulVec_apply, mul_comm]
  · intro j _ hj
    simp [vecMulVec_apply, hj]
  · simp

/-- **The residual of a Ritz pair.** Suppose the Arnoldi process runs $k$ steps without stopping,
and let $H_k s = \theta s$ with $\lVert s \rVert = 1$ and $y = V_k s$. Then
$\lVert A y - \theta y \rVert = \lvert h_{k + 1, k} \rvert \, \lvert e_k^{\mathsf T} s \rvert$. If
$A$ is symmetric, then some eigenvalue $\lambda$ of $A$ satisfies
$\lvert \lambda - \theta \rvert \le \lvert h_{k + 1, k} \rvert \, \lvert e_k^{\mathsf T} s \rvert$.

In Lean: the run of the Arnoldi process enters through the Arnoldi relation
`A V_k = V_k H_k + h_{k+1,k} v_{k+1} e_kᵀ` and `‖v_{k+1}‖ = 1`, which is all the proof uses; the
columns are indexed by `Fin (k + 1)`, so the `k` of the book is `k + 1` here, and `e_k` is
`Pi.single (Fin.last k) 1`. The norm is `√(r ⬝ᵥ r)`. The theorem also gives the residual itself,
`(h_{k+1,k} s_k) v_{k+1}`, and it holds for every `s`, not only for `‖s‖ = 1`.

Partial: The second sentence, the bound for a symmetric `A`, is not formalized. -/
@[book "prop:arn-residual"]
theorem arn_residual {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (h : ℝ) (v : Fin n → ℝ)
    (hrel : A * V = V * H + h • vecMulVec v (Pi.single (Fin.last k) 1)) (hv : v ⬝ᵥ v = 1)
    (θ : ℝ) (s : Fin (k + 1) → ℝ) (hs : H *ᵥ s = θ • s) :
    A *ᵥ (V *ᵥ s) - θ • V *ᵥ s = (h * s (Fin.last k)) • v ∧
      √((A *ᵥ (V *ᵥ s) - θ • V *ᵥ s) ⬝ᵥ (A *ᵥ (V *ᵥ s) - θ • V *ᵥ s)) =
        |h| * |s (Fin.last k)| := by
  have h1 : A *ᵥ (V *ᵥ s) - θ • V *ᵥ s = (h * s (Fin.last k)) • v := by
    rw [mulVec_mulVec, hrel, add_mulVec, ← mulVec_mulVec, hs, mulVec_smul, smul_mulVec,
      arn_vecMulVec_single, smul_smul, add_sub_cancel_left]
  refine ⟨h1, ?_⟩
  rw [h1, dotProduct_smul, smul_dotProduct, hv]
  simp only [smul_eq_mul, mul_one]
  rw [← sq, Real.sqrt_sq_eq_abs, abs_mul]

/-- **Lanczos process.** Let $A$ be a symmetric $n \times n$ matrix and $v \ne 0$. The Lanczos
process sets $v_0 = 0$, $\beta_0 = 0$, $v_1 = v / \lVert v \rVert$, and for $j = 1, 2, \dots$
$w = A v_j - \beta_{j - 1} v_{j - 1}$, $\alpha_j = v_j^{\mathsf T} w$, $w \leftarrow w - \alpha_j
v_j$, $\beta_j = \lVert w \rVert$, $v_{j + 1} = w / \beta_j$. It stops when $\beta_j = 0$. After
$k$ steps, $T_k$ is the $k \times k$ symmetric tridiagonal matrix with the diagonal
$\alpha_1, \dots, \alpha_k$ and the entries $\beta_1, \dots, \beta_{k - 1}$ beside it, and
$A V_k = V_k T_k + \beta_k v_{k + 1} e_k^{\mathsf T}$.

In Lean: `ArnLanczos A v k q α β` says that the vectors `q j = v_j` and the numbers `α j`, `β j`
are those of `k` steps of the process, with `‖w‖ = √(w ⬝ᵥ w)`. The step `v_{j+1} = w / β_j` is
written `β_j v_{j+1} = w`, so it also covers the last step, and `β_j ≠ 0` for `j < k` says that
the process does not stop before step `k`. The definition does not ask `A` to be symmetric. The
relation `A V_k = V_k T_k + β_k v_{k+1} e_kᵀ` is `arn_lanczos_relation`, just below, one column at
a time. -/
@[book "def:arn-lanczos"]
def ArnLanczos {n : Type*} [Fintype n] (A : Matrix n n ℝ) (v : n → ℝ) (k : ℕ) (q : ℕ → n → ℝ)
    (α β : ℕ → ℝ) : Prop :=
  q 0 = 0 ∧ β 0 = 0 ∧ q 1 = (√(v ⬝ᵥ v))⁻¹ • v ∧
    ∀ j, 1 ≤ j → j ≤ k →
      α j = q j ⬝ᵥ (A *ᵥ q j - β (j - 1) • q (j - 1)) ∧
      β j = √((A *ᵥ q j - β (j - 1) • q (j - 1) - α j • q j) ⬝ᵥ
        (A *ᵥ q j - β (j - 1) • q (j - 1) - α j • q j)) ∧
      β j • q (j + 1) = A *ᵥ q j - β (j - 1) • q (j - 1) - α j • q j ∧
      (j < k → β j ≠ 0)

/-- The Lanczos relation one column at a time: `A v_j = β_{j-1} v_{j-1} + α_j v_j + β_j v_{j+1}`.
Column `j` of `V_k T_k` is `β_{j-1} v_{j-1} + α_j v_j + β_j v_{j+1}` for `j < k`, with
`β_0 v_0 = 0`; for `j = k` the last term is the correction `β_k v_{k+1} e_kᵀ`. -/
theorem arn_lanczos_relation {n : Type*} [Fintype n] {A : Matrix n n ℝ} {v : n → ℝ} {k : ℕ}
    {q : ℕ → n → ℝ} {α β : ℕ → ℝ} (h : ArnLanczos A v k q α β) {j : ℕ} (hj1 : 1 ≤ j)
    (hjk : j ≤ k) :
    A *ᵥ q j = β (j - 1) • q (j - 1) + α j • q j + β j • q (j + 1) := by
  rw [(h.2.2.2 j hj1 hjk).2.2.1]
  abel

end Math3.C3
