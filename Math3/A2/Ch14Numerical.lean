/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Span.Basic
import Math3.Core

/-!
# A2 Chapter 14: numerical linear algebra

This module states and proves the results of Chapter 14 of the volume A2.

* The bound `γ_n` for a product of rounding factors.
* Hessenberg matrices, and the identity of a QR step.
* Krylov subspaces, and the eigenvalues of the Arnoldi matrix when the Arnoldi method stops.

The machine epsilon, the rounding error of an inner product, backward stability and the
stability of Householder QR depend on the rounding model of the hardware, and the book gives them
no Lean form. The growth factor, the reduction to Hessenberg form, the other parts of the QR step
and of the Arnoldi relation, the optimality of conjugate gradients and the randomized range
finder are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A2

open scoped Matrix

/-! ### Floating point -/

/-- Let `|δ_i| ≤ u` for `i = 1, …, n` and `nu < 1`. Then `∏_{i=1}^n (1 + δ_i) = 1 + θ` with
`|θ| ≤ γ_n = nu / (1 - nu)`.

In Lean: `u ≥ 0`, and `θ` is `∏ (1 + δ_i) - 1`. -/
@[book "lem:nla-gamma"]
theorem nla_gamma {n : ℕ} (δ : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hδ : ∀ i, |δ i| ≤ u)
    (hnu : n * u < 1) : |∏ i, (1 + δ i) - 1| ≤ n * u / (1 - n * u) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu1 : u < 1 := by nlinarith
  have hpos : 0 < 1 - n * u := by linarith
  have hnu0 : 0 ≤ n * u := mul_nonneg (Nat.cast_nonneg n) hu
  have hlo : (1 - u) ^ n ≤ ∏ i, (1 + δ i) := by
    rw [← Fin.prod_const]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · linarith
    · linarith [neg_abs_le (δ i), hδ i]
  have hhi : ∏ i, (1 + δ i) ≤ (1 + u) ^ n := by
    rw [← Fin.prod_const]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · linarith [neg_abs_le (δ i), hδ i]
    · linarith [le_abs_self (δ i), hδ i]
  have hbern : 1 + n * (-u) ≤ (1 - u) ^ n := by
    rw [sub_eq_add_neg]
    exact one_add_mul_le_pow (by linarith) n
  have hexp : (1 + u) ^ n ≤ Real.exp (n * u) := by
    calc (1 + u) ^ n ≤ Real.exp u ^ n := by
          gcongr
          linarith [Real.add_one_le_exp u]
      _ = Real.exp (n * u) := by rw [← Real.exp_nat_mul]
  have hexp2 : Real.exp (n * u) * (1 - n * u) ≤ 1 := by
    have h := Real.add_one_le_exp (-(n * u))
    have h2 : Real.exp (n * u) * Real.exp (-(n * u)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (n * u)]
  have hup : ∏ i, (1 + δ i) ≤ 1 / (1 - n * u) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  rw [abs_le]
  constructor
  · have : n * u ≤ n * u / (1 - n * u) := by
      rw [le_div_iff₀ hpos]
      nlinarith
    linarith
  · have : 1 / (1 - n * u) - 1 = n * u / (1 - n * u) := by
      field_simp
      ring
    linarith

/-! ### Hessenberg matrices and the QR algorithm -/

/-- A square matrix `H` is an upper Hessenberg matrix if `h_ij = 0` whenever `i > j + 1`. It is
unreduced if moreover `h_{j+1,j} ≠ 0` for every `j`.

In Lean: the indices are `Fin n`, and `NlaUnreduced` asks `h_{j+1,j} ≠ 0` for each `j` with
`j + 1 < n`. By `nlaHessenberg_of_blockTriangular`, an upper triangular matrix, in the sense of
Mathlib's `Matrix.BlockTriangular H id`, is upper Hessenberg. -/
@[book "def:nla-hessenberg"]
def NlaHessenberg {F : Type*} [Zero F] {n : ℕ} (H : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j : Fin n, j.val + 1 < i.val → H i j = 0

/-- An upper Hessenberg matrix is unreduced if `h_{j+1,j} ≠ 0` for every `j`. -/
@[book "def:nla-hessenberg"]
def NlaUnreduced {F : Type*} [Zero F] {n : ℕ} (H : Matrix (Fin n) (Fin n) F) : Prop :=
  NlaHessenberg H ∧ ∀ (i j : Fin n), i.val = j.val + 1 → H i j ≠ 0

/-- An upper triangular matrix is upper Hessenberg. -/
theorem nlaHessenberg_of_blockTriangular {F : Type*} [Zero F] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) F) (hH : H.BlockTriangular id) : NlaHessenberg H :=
  fun i j hij => hH (show j < i from Fin.lt_def.2 (by omega))

/-- Let `H` be an `n × n` upper Hessenberg matrix and `s` a real number. Let `G_1, …, G_{n-1}` be
the plane rotations that reduce `H - sI` to an upper triangular
`R = G_{n-1}ᵀ ⋯ G_1ᵀ (H - sI)`, and let `Q = G_1 ⋯ G_{n-1}`. Then `H' = RQ + sI = QᵀHQ`, so `H'`
has the eigenvalues of `H`, and `H'` is upper Hessenberg.

In Lean: the identity `RQ + sI = QᵀHQ` holds for each orthogonal `Q` and `R = Qᵀ(H - sI)`, and
`H'` has the characteristic polynomial of `H`, so it has the eigenvalues of `H`.

Partial: The theorem holds for each orthogonal `Q`, and it does not state that `H'` is upper
Hessenberg, which needs `Q` to be the product of the plane rotations. -/
@[book "thm:nla-qr-step"]
theorem nla_qr_step {n : Type*} [Fintype n] [DecidableEq n] (H Q R : Matrix n n ℝ) (s : ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (hR : R = Qᵀ * (H - s • 1)) :
    R * Q + s • 1 = Qᵀ * H * Q ∧ Matrix.charpoly (R * Q + s • 1) = Matrix.charpoly H := by
  have h : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).1 hQ
  have h' : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).1 hQ
  have e : R * Q + s • 1 = Qᵀ * H * Q := by
    rw [hR, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, h]
    abel
  refine ⟨e, ?_⟩
  rw [e, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, h', Matrix.one_mul]

/-! ### Krylov subspaces -/

/-- Let `A` be an `n × n` matrix and `b ≠ 0`. The Krylov subspace of order `k` is
`K_k(A, b) = span {b, Ab, A^2 b, …, A^{k-1} b}`.

In Lean: the span is `Submodule.span`, and the definition does not need `b ≠ 0`. By
`pow_mulVec_mem_nlaKrylov`, `A^i b` lies in `K_k(A, b)` for `i < k`. -/
@[book "def:nla-krylov-subspace"]
def nlaKrylov {F n : Type*} [Field F] [Fintype n] [DecidableEq n] (A : Matrix n n F)
    (b : n → F) (k : ℕ) : Submodule F (n → F) :=
  Submodule.span F (Set.range fun i : Fin k => (A ^ (i : ℕ)) *ᵥ b)

/-- The vector `A^i b` lies in `K_k(A, b)` for `i < k`. -/
theorem pow_mulVec_mem_nlaKrylov {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
    (A : Matrix n n F) (b : n → F) {i k : ℕ} (hi : i < k) : (A ^ i) *ᵥ b ∈ nlaKrylov A b k :=
  Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- If the Arnoldi method runs `k` steps with `h_{j+1,j} ≠ 0` for `j < k`, then `q_1, …, q_k` is
an orthonormal basis of `K_k(A, b)`. With `Q_k = [q_1 ⋯ q_k]` and the `k × k` upper Hessenberg
`H_k = (h_ij)`, `AQ_k = Q_k H_k + h_{k+1,k} q_{k+1} e_kᵀ` and `H_k = Q_kᵀ A Q_k`. If
`h_{k+1,k} = 0`, then `K_k(A, b)` is invariant under `A`, and every eigenvalue of `H_k` is an
eigenvalue of `A`.

In Lean: this is the last claim. For `h_{k+1,k} = 0` the relation is `AQ_k = Q_k H_k`, and the
columns of `Q_k` are independent, so that `Q_k x = 0` only for `x = 0`.

Partial: The other claims, that the columns are orthonormal and the relation between `A` and `H_k`,
are left out. -/
theorem nla_arnoldi_eigenvalue {F n k : Type*} [Field F] [Fintype n] [Fintype k]
    (A : Matrix n n F) (Q : Matrix n k F) (H : Matrix k k F)
    (hQ : ∀ x : k → F, Q *ᵥ x = 0 → x = 0) (hAQ : A * Q = Q * H) {μ : F} {v : k → F}
    (hv : v ≠ 0) (hHv : H *ᵥ v = μ • v) : ∃ w : n → F, w ≠ 0 ∧ A *ᵥ w = μ • w := by
  refine ⟨Q *ᵥ v, fun h => hv (hQ v h), ?_⟩
  rw [Matrix.mulVec_mulVec, hAQ, ← Matrix.mulVec_mulVec, hHv, Matrix.mulVec_smul]

end Math3.A2
