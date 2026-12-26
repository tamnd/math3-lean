/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Math3.C3.Ch10ArnoldiLanczos

/-!
# C3 Numerical Linear Algebra, Chapter 11: GMRES

This file states the chapter on GMRES and the methods next to it. It covers:

* the Krylov space `𝒦_k(A, r)` and the GMRES iterate, as the minimizer of the residual;
* the residual polynomial of a step;
* that the residual norms do not increase and that GMRES ends at the degree of an annihilating
  polynomial of `r_0`;
* restarted GMRES, the full orthogonalization method and its residual, and BiCG.

Not stated here: the residual from the Givens rotations, breakdown, the eigenvalue, disc, Elman
and pseudospectral bounds, the theorem of Greenbaum, Pták and Strakoš, stagnation on the cyclic
shift, the theorem of Faber and Manteuffel, MINRES and its bound on two intervals, and the
stability of GMRES with modified Gram-Schmidt. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Matrix Polynomial

namespace Math3.C3

/-- The linear map `p ↦ p(A) r` from the real polynomials to the vectors. -/
noncomputable def gmrKrylovMap {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (r : n → ℝ) : ℝ[X] →ₗ[ℝ] (n → ℝ) where
  toFun p := aeval A p *ᵥ r
  map_add' p q := by rw [map_add, add_mulVec]
  map_smul' c p := by rw [map_smul, smul_mulVec, RingHom.id_apply]

theorem gmrKrylovMap_apply {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (r : n → ℝ) (p : ℝ[X]) : gmrKrylovMap A r p = aeval A p *ᵥ r :=
  rfl

/-- The Krylov space `𝒦_k(A, r)`: the vectors `p(A) r` with `deg p < k`, which is the span of
`r, A r, …, A^{k-1} r`. -/
noncomputable def gmrKrylov {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (r : n → ℝ) (k : ℕ) : Submodule ℝ (n → ℝ) :=
  (degreeLT ℝ k).map (gmrKrylovMap A r)

theorem gmr_krylov_mono {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (r : n → ℝ)
    {k l : ℕ} (h : k ≤ l) : gmrKrylov A r k ≤ gmrKrylov A r l :=
  Submodule.map_mono (degreeLT_mono h)

/-- The GMRES iterate of step `k` from `x_0`: `x ∈ x_0 + 𝒦_k(A, r_0)` with `r_0 = b - A x_0`, and
no vector of `x_0 + 𝒦_k(A, r_0)` has a smaller residual. The residual norm enters as its square
`r ⬝ᵥ r`, which has the same minimizers. -/
def GmrIterate {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (b x0 : n → ℝ) (k : ℕ)
    (x : n → ℝ) : Prop :=
  x - x0 ∈ gmrKrylov A (b - A *ᵥ x0) k ∧
    ∀ y, y - x0 ∈ gmrKrylov A (b - A *ᵥ x0) k →
      (b - A *ᵥ x) ⬝ᵥ (b - A *ᵥ x) ≤ (b - A *ᵥ y) ⬝ᵥ (b - A *ᵥ y)

/-- **Residual polynomial.** Let $\mathcal{P}_k^0$ be the set of the real polynomials $p$ of degree
at most $k$ with $p(0) = 1$. The residual polynomial of step $k$ of GMRES is the
$p_k \in \mathcal{P}_k^0$ with $r_k = p_k(A) r_0$.

In Lean: `GmrResidualPolynomial A r₀ r k p` says that `p ∈ 𝒫_k^0` and `r = p(A) r₀`. That the
residual of every vector of `x_0 + 𝒦_k(A, r_0)`, so also of the GMRES iterate, has such a
polynomial is `gmr_residual_polynomial_exists`, just below. -/
@[book "def:gmr-residual-polynomial"]
def GmrResidualPolynomial {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (r0 r : n → ℝ) (k : ℕ) (p : ℝ[X]) : Prop :=
  p.natDegree ≤ k ∧ p.eval 0 = 1 ∧ r = aeval A p *ᵥ r0

theorem gmr_residual_polynomial_exists {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b x0 x : n → ℝ) (k : ℕ) (h : x - x0 ∈ gmrKrylov A (b - A *ᵥ x0) k) :
    ∃ p, GmrResidualPolynomial A (b - A *ᵥ x0) (b - A *ᵥ x) k p := by
  obtain ⟨s, hs, hsx⟩ := Submodule.mem_map.1 h
  rw [gmrKrylovMap_apply] at hsx
  refine ⟨1 - X * s, ?_⟩
  unfold GmrResidualPolynomial
  refine ⟨(natDegree_sub_le _ _).trans (max_le (by simp) ?_), by simp, ?_⟩
  · by_cases hs0 : s = 0
    · simp [hs0]
    · rw [natDegree_X_mul hs0]
      have := (natDegree_lt_iff_degree_lt hs0).2 (mem_degreeLT.1 hs)
      omega
  · rw [map_sub, map_one, map_mul, aeval_X, sub_mulVec, one_mulVec, ← mulVec_mulVec, hsx,
      mulVec_sub A x x0]
    abel

/-- **Monotone and finite.** The residual norms of GMRES do not increase. If $d$ is the degree of
the minimal polynomial of $r_0$ with respect to $A$, then $r_d = 0$.

In Lean: the first part compares the GMRES iterates of steps `k` and `k + 1`, with the squared
norms. The second part takes a polynomial `q` of degree at most `k` with `q(A) r_0 = 0` and
`q(0) ≠ 0` and gives `r_k = 0`.

Partial: The minimal polynomial of `r_0` is not defined here. It is such a `q` with `k = d` when `A`
is nonsingular, since then its constant term is not zero. -/
@[book "prop:gmr-finite"]
theorem gmr_finite {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (b x0 : n → ℝ)
    (k : ℕ) :
    (∀ x x', GmrIterate A b x0 k x → GmrIterate A b x0 (k + 1) x' →
      (b - A *ᵥ x') ⬝ᵥ (b - A *ᵥ x') ≤ (b - A *ᵥ x) ⬝ᵥ (b - A *ᵥ x)) ∧
    ∀ q : ℝ[X], q.degree ≤ k → q.eval 0 ≠ 0 → aeval A q *ᵥ (b - A *ᵥ x0) = 0 →
      ∀ x, GmrIterate A b x0 k x → b - A *ᵥ x = 0 := by
  refine ⟨fun x x' hx hx' => hx'.2 x (gmr_krylov_mono A _ (Nat.le_succ k) hx.1), ?_⟩
  intro q hq hq0 hqr x hx
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ[X], p = C (q.eval 0)⁻¹ * q := ⟨_, rfl⟩
  have hp1 : p.eval 0 = 1 := by rw [hpdef, eval_mul, eval_C, inv_mul_cancel₀ hq0]
  have hpne : p ≠ 0 := by
    intro h
    rw [h, eval_zero] at hp1
    exact zero_ne_one hp1
  have hpdeg : p.degree ≤ k := by
    rw [hpdef, degree_C_mul (inv_ne_zero hq0)]
    exact hq
  have hpr : aeval A p *ᵥ (b - A *ᵥ x0) = 0 := by
    rw [hpdef, map_mul, aeval_C, ← mulVec_mulVec, hqr, mulVec_zero]
  have hsplit : X * divX p + C (p.coeff 0) = p := X_mul_divX_add p
  rw [coeff_zero_eq_eval_zero, hp1, C_1] at hsplit
  obtain ⟨y, hydef⟩ : ∃ y, y = x0 - aeval A (divX p) *ᵥ (b - A *ᵥ x0) := ⟨_, rfl⟩
  have hy : y - x0 ∈ gmrKrylov A (b - A *ᵥ x0) k := by
    refine Submodule.mem_map.2 ⟨-divX p, mem_degreeLT.2 ?_, ?_⟩
    · rw [degree_neg]
      exact (degree_divX_lt hpne).trans_le hpdeg
    · rw [gmrKrylovMap_apply, map_neg, neg_mulVec, hydef]
      abel
  have hry : b - A *ᵥ y = aeval A p *ᵥ (b - A *ᵥ x0) := by
    rw [← hsplit, map_add, map_mul, aeval_X, map_one, add_mulVec, one_mulVec, ← mulVec_mulVec,
      hydef, mulVec_sub A x0]
    abel
  have hle := hx.2 y hy
  rw [hry, hpr, dotProduct_zero] at hle
  exact dotProduct_self_eq_zero.1
    (le_antisymm hle (Finset.sum_nonneg fun i _ => mul_self_nonneg _))

/-- **Restarted GMRES.** Restarted GMRES, or GMRES($m$), runs $m$ steps of GMRES from $x_0$,
replaces $x_0$ by $x_m$, and repeats. Each $m$ steps form a cycle.

In Lean: `GmrRestarted A b m x₀ xs` says that `xs 0 = x₀` and that `xs (c + 1)` is the GMRES
iterate of step `m` from `xs c`, so `xs c` is the start of cycle `c`. -/
@[book "def:gmr-restarted"]
def GmrRestarted {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (b : n → ℝ) (m : ℕ)
    (x0 : n → ℝ) (xs : ℕ → n → ℝ) : Prop :=
  xs 0 = x0 ∧ ∀ c, GmrIterate A b (xs c) m (xs (c + 1))

/-- **Full orthogonalization method.** The full orthogonalization method, FOM, takes
$x_k = x_0 + V_k y_k$ with $H_k y_k = \beta e_1$, when $H_k$ is nonsingular.

In Lean: `GmrFom V H β x₀ x` for the matrices `V_k` and `H_k` of the Arnoldi process, with the
columns indexed by `Fin (k + 1)`, and `β = ‖r_0‖`. With the Arnoldi relation the residual is a
multiple of `v_{k+1}`; this is `gmr_fom_residual`, just below. -/
@[book "def:gmr-fom"]
def GmrFom {n : Type*} [Fintype n] {k : ℕ} (V : Matrix n (Fin (k + 1)) ℝ)
    (H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (β : ℝ) (x0 x : n → ℝ) : Prop :=
  IsUnit H.det ∧ ∃ y, H *ᵥ y = β • Pi.single 0 1 ∧ x = x0 + V *ᵥ y

/-- The FOM residual: from `A V_k = V_k H_k + h_{k+1,k} v_{k+1} e_kᵀ` and `r_0 = β v_1`, the
residual of the FOM vector is `-(h_{k+1,k} e_kᵀ y_k) v_{k+1}`. -/
theorem gmr_fom_residual {n : ℕ} {k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (k + 1)) ℝ) (H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (h : ℝ)
    (v : Fin n → ℝ) (hrel : A * V = V * H + h • vecMulVec v (Pi.single (Fin.last k) 1))
    (b x0 x : Fin n → ℝ) (β : ℝ) (hr0 : b - A *ᵥ x0 = β • V *ᵥ Pi.single 0 1)
    (hf : GmrFom V H β x0 x) : ∃ y : Fin (k + 1) → ℝ, b - A *ᵥ x = -(h * y (Fin.last k)) • v := by
  obtain ⟨-, y, hy, rfl⟩ := hf
  refine ⟨y, ?_⟩
  calc b - A *ᵥ (x0 + V *ᵥ y) = (b - A *ᵥ x0) - (A * V) *ᵥ y := by
        rw [mulVec_add, ← mulVec_mulVec]
        abel
    _ = -(h * y (Fin.last k)) • v := by
        rw [hr0, hrel, add_mulVec, ← mulVec_mulVec, hy, smul_mulVec, arn_vecMulVec_single,
          mulVec_smul, smul_smul]
        module

/-- **BiCG.** Let $\tilde{r}_0$ satisfy $\tilde{r}_0^{\mathsf T} r_0 \ne 0$. The biconjugate
gradient method, BiCG, takes $x_k \in x_0 + \mathcal{K}_k(A, r_0)$ with
$r_k \perp \mathcal{K}_k(A^{\mathsf T}, \tilde{r}_0)$.

In Lean: `GmrBiCG A b x₀ r̃₀ k x` says that `x` is such an `x_k`. -/
@[book "def:gmr-bicg"]
def GmrBiCG {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (b x0 rt : n → ℝ) (k : ℕ)
    (x : n → ℝ) : Prop :=
  rt ⬝ᵥ (b - A *ᵥ x0) ≠ 0 ∧ x - x0 ∈ gmrKrylov A (b - A *ᵥ x0) k ∧
    ∀ w ∈ gmrKrylov Aᵀ rt k, w ⬝ᵥ (b - A *ᵥ x) = 0

end Math3.C3
