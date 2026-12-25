/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.LinearCombination
import Math3.Core
import Math3.A2.Ch07Rational

/-!
# C1 Chapter 9: Computing Eigenvalues

The statements of Chapter 9 of C1 Numerical Analysis: the condition number of an eigenvalue, the
quadratic accuracy of the Rayleigh quotient, simultaneous iteration and the QR algorithm, the
Wilkinson shift, the Sturm sequence of a symmetric tridiagonal matrix, and the companion matrix,
whose roots are eigenvalues with explicit left eigenvectors.

These statements are not stated here: the first-order change of an eigenvalue
`prop:evc-condition-first-order`, the Jordan block under a small change
`prop:evc-jordan-perturbation`, the rate of the power method `thm:evc-power-rate`, the rate of
inverse iteration `prop:evc-inverse-rate`, the cubic convergence of the Rayleigh quotient
iteration `thm:evc-rqi-cubic`, the Sturm count `thm:evc-sturm-count`, and the progress of a
Jacobi rotation `prop:evc-jacobi-off`. Of `thm:evc-rayleigh-symmetric` the bound for one vector is
stated, and of `prop:evc-companion` the left eigenvectors are stated.
-/

namespace Math3.C1

open Finset Matrix

/-! ### Conditioning and the Rayleigh quotient -/

/-- The condition number of an eigenvalue (`def:evc-eigenvalue-condition`): for a simple
eigenvalue with a right eigenvector `x` and a left eigenvector `y`,
`κ(λ) = ‖y‖₂ ‖x‖₂ / |y* x|`. -/
@[book "def:evc-eigenvalue-condition"]
noncomputable def evcCond {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ‖y‖ * ‖x‖ / ‖inner ℂ y x‖

/-- The condition number of an eigenvalue is at least `1`, by the Cauchy-Schwarz inequality. -/
theorem one_le_evcCond {n : ℕ} {x y : EuclideanSpace ℂ (Fin n)} (h : inner ℂ y x ≠ 0) :
    1 ≤ evcCond x y := by
  rw [evcCond, le_div_iff₀ (norm_pos_iff.mpr h), one_mul]
  exact norm_inner_le_norm y x

/-- The quadratic accuracy of the Rayleigh quotient (`thm:evc-rayleigh-symmetric`): let `T` be
symmetric with an orthonormal basis of eigenvectors `v i` and eigenvalues `μ i` in `[m, M]`. For
`x ≠ 0` with `cos θ = ⟪v j, x⟫ / ‖x‖`, the Rayleigh quotient `R(x) = ⟪T x, x⟫ / ‖x‖²` satisfies
`|R(x) - μ j| ≤ (M - m) sin² θ`.

Partial: The bound for the power method,
`|R(x_k) - λ_1| ≤ (λ_max - λ_min) tan² ∠(x_0, v_1) |λ_2 / λ_1|^{2k}`, is left out. -/
@[book "thm:evc-rayleigh-symmetric"]
theorem evc_rayleigh_symmetric {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (v : OrthonormalBasis ι ℝ E)
    {μ : ι → ℝ} (hv : ∀ i, T (v i) = μ i • v i) {m M : ℝ} (hm : ∀ i, m ≤ μ i)
    (hM : ∀ i, μ i ≤ M) (j : ι) {x : E} (hx : x ≠ 0) :
    |inner ℝ (T x) x / ‖x‖ ^ 2 - μ j| ≤ (M - m) * (1 - (inner ℝ (v j) x / ‖x‖) ^ 2) := by
  classical
  have hx2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  have hn : ‖x‖ ^ 2 = ∑ i, inner ℝ (v i) x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← v.sum_inner_mul_inner x x]
    exact sum_congr rfl fun i _ => by rw [real_inner_comm (v i) x, sq]
  have hq : inner ℝ (T x) x = ∑ i, μ i * inner ℝ (v i) x ^ 2 := by
    rw [← v.sum_inner_mul_inner (T x) x]
    refine sum_congr rfl fun i _ => ?_
    rw [hT x (v i), hv i, inner_smul_right, real_inner_comm (v i) x]
    ring
  have key : inner ℝ (T x) x - μ j * ‖x‖ ^ 2 =
      ∑ i ∈ univ.erase j, (μ i - μ j) * inner ℝ (v i) x ^ 2 := by
    rw [hq, hn, mul_sum, ← sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [sub_self, zero_add]
    exact sum_congr rfl fun i _ => by ring
  have key2 : ‖x‖ ^ 2 - inner ℝ (v j) x ^ 2 = ∑ i ∈ univ.erase j, inner ℝ (v i) x ^ 2 := by
    rw [hn, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    ring
  have hb : |inner ℝ (T x) x - μ j * ‖x‖ ^ 2| ≤
      (M - m) * (‖x‖ ^ 2 - inner ℝ (v j) x ^ 2) := by
    rw [key, key2, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_sq]
    have h1 : |μ i - μ j| ≤ M - m := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [hm i, hM i, hm j, hM j]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have e1 : inner ℝ (T x) x / ‖x‖ ^ 2 - μ j = (inner ℝ (T x) x - μ j * ‖x‖ ^ 2) / ‖x‖ ^ 2 := by
    rw [sub_div, mul_div_assoc, div_self hx2.ne', mul_one]
  have e2 : 1 - (inner ℝ (v j) x / ‖x‖) ^ 2 = (‖x‖ ^ 2 - inner ℝ (v j) x ^ 2) / ‖x‖ ^ 2 := by
    rw [div_pow, sub_div, div_self hx2.ne']
  rw [e1, e2, abs_div, abs_of_pos hx2, ← mul_div_assoc]
  gcongr

/-! ### Simultaneous iteration and the QR algorithm -/

/-- Simultaneous iteration (`def:evc-simultaneous`): `Q̂ 0` has orthonormal columns, and for each
`k`, `A Q̂_k = Q̂_{k+1} R̂_{k+1}` is a QR factorization: `Q̂_{k+1}` has orthonormal columns and
`R̂_{k+1}` is upper triangular with a positive diagonal. -/
@[book "def:evc-simultaneous"]
def EvcSimultaneous {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Q : ℕ → Matrix (Fin n) (Fin p) ℝ)
    (R : ℕ → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  (Q 0)ᵀ * Q 0 = 1 ∧ ∀ k, A * Q k = Q (k + 1) * R (k + 1) ∧ (Q (k + 1))ᵀ * Q (k + 1) = 1 ∧
    (R (k + 1)).BlockTriangular id ∧ ∀ i, 0 < R (k + 1) i i

/-- A run of the unshifted QR algorithm: `A_0 = A`, and for each `k`, `A_k = Q_{k+1} R_{k+1}` with
`Q_{k+1}` orthogonal and `R_{k+1}` upper triangular with a positive diagonal, and
`A_{k+1} = R_{k+1} Q_{k+1}`. -/
def EvcQrRun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (As Q R : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  As 0 = A ∧ ∀ k, As k = Q (k + 1) * R (k + 1) ∧ As (k + 1) = R (k + 1) * Q (k + 1) ∧
    (Q (k + 1))ᵀ * Q (k + 1) = 1 ∧ (R (k + 1)).BlockTriangular id ∧ ∀ i, 0 < R (k + 1) i i

/-- The product `Q̄_k = Q_1 Q_2 ⋯ Q_k`. -/
def evcQbar {n : ℕ} (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 => evcQbar Q k * Q (k + 1)

/-- The product `R̄_k = R_k ⋯ R_2 R_1`. -/
def evcRbar {n : ℕ} (R : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 => R (k + 1) * evcRbar R k

/-- QR and simultaneous iteration (`thm:evc-qr-simultaneous`): for a run of the QR algorithm,
`A^k = Q̄_k R̄_k` and `A_k = Q̄_kᵀ A Q̄_k`, and the matrices `Q̄_k` with the factors `R_k` are a run
of simultaneous iteration with `p = n` and `Q̂_0 = I`. -/
@[book "thm:evc-qr-simultaneous"]
theorem evc_qr_simultaneous {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {As Q R : ℕ → Matrix (Fin n) (Fin n) ℝ} (h : EvcQrRun A As Q R) :
    (∀ k, A ^ k = evcQbar Q k * evcRbar R k) ∧ (∀ k, As k = (evcQbar Q k)ᵀ * A * evcQbar Q k) ∧
    EvcSimultaneous A (evcQbar Q) R := by
  obtain ⟨h0, hs⟩ := h
  have hAQ : ∀ k, A * evcQbar Q k = evcQbar Q k * As k := by
    intro k
    induction k with
    | zero => simp [evcQbar, h0]
    | succ k ih =>
      change A * (evcQbar Q k * Q (k + 1)) = evcQbar Q k * Q (k + 1) * As (k + 1)
      rw [← Matrix.mul_assoc, ih, (hs k).1, (hs k).2.1]
      simp only [Matrix.mul_assoc]
  have hpow : ∀ k, A ^ k = evcQbar Q k * evcRbar R k := by
    intro k
    induction k with
    | zero => simp [evcQbar, evcRbar]
    | succ k ih =>
      rw [pow_succ', ih, ← Matrix.mul_assoc, hAQ k, (hs k).1]
      change _ = evcQbar Q k * Q (k + 1) * (R (k + 1) * evcRbar R k)
      simp only [Matrix.mul_assoc]
  have horth : ∀ k, (evcQbar Q k)ᵀ * evcQbar Q k = 1 := by
    intro k
    induction k with
    | zero => simp [evcQbar]
    | succ k ih =>
      change (evcQbar Q k * Q (k + 1))ᵀ * (evcQbar Q k * Q (k + 1)) = 1
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (evcQbar Q k)ᵀ, ih,
        Matrix.one_mul, (hs k).2.2.1]
  have hconj : ∀ k, As k = (evcQbar Q k)ᵀ * A * evcQbar Q k := fun k => by
    rw [Matrix.mul_assoc, hAQ k, ← Matrix.mul_assoc, horth k, Matrix.one_mul]
  refine ⟨hpow, hconj, horth 0, fun k => ⟨?_, horth (k + 1), (hs k).2.2.2.1, (hs k).2.2.2.2⟩⟩
  rw [hAQ k, (hs k).1]
  change _ = evcQbar Q k * Q (k + 1) * R (k + 1)
  rw [Matrix.mul_assoc]

/-- The sign with `sign 0 = 1`, as in the Wilkinson shift. -/
noncomputable def evcSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

/-- The Wilkinson shift (`def:evc-wilkinson-shift`) of a symmetric trailing block
`[[a, b], [b, d]]`: the eigenvalue of the block closer to `d`,
`s = d - sign(δ) b² / (|δ| + √(δ² + b²))` with `δ = (a - d) / 2` and `sign 0 = 1`. -/
@[book "def:evc-wilkinson-shift"]
noncomputable def evcWilkinson (a b d : ℝ) : ℝ :=
  d - evcSign ((a - d) / 2) * b ^ 2 / (|(a - d) / 2| + √(((a - d) / 2) ^ 2 + b ^ 2))

/-! ### Sturm sequences and the companion matrix -/

/-- The Sturm sequence (`def:evc-sturm`) of the symmetric tridiagonal matrix with the diagonal
`a_1, ..., a_n` and the off-diagonal `b_1, ..., b_{n-1}` at the point `x`: the leading minors
`q_i(x) = det(T_i - x I)`, computed by `q_0 = 1`, `q_1 = a_1 - x` and
`q_i = (a_i - x) q_{i-1} - b_{i-1}² q_{i-2}`. -/
@[book "def:evc-sturm"]
noncomputable def evcSturm (a b : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a 1 - x
  | i + 2 => (a (i + 2) - x) * evcSturm a b x (i + 1) - b (i + 1) ^ 2 * evcSturm a b x i

/-- The Sturm count `ν(x)`: the number of sign changes in `q_0(x), ..., q_n(x)`. -/
noncomputable def evcSturmCount (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℕ :=
  ((range n).filter fun i => evcSturm a b x i * evcSturm a b x (i + 1) < 0).card

/-- Roots as eigenvalues (`prop:evc-companion`): for a monic `p` with a root `r`, the row vector
`w_r = (1, r, r², ..., r^{n-1})` is a left eigenvector of the companion matrix `C` of `p`:
`w_r C = r w_r`.

Partial: That the characteristic polynomial of `C` is `p` is left out. -/
@[book "prop:evc-companion"]
theorem evc_companion {F : Type*} [Field F] {p : Polynomial F} (hp : p.Monic) {r : F}
    (hr : p.IsRoot r) :
    (fun i : Fin p.natDegree => r ^ (i : ℕ)) ᵥ* Math3.A2.rcfCompanion p =
      r • fun i : Fin p.natDegree => r ^ (i : ℕ) := by
  funext j
  simp only [vecMul, dotProduct, Math3.A2.rcfCompanion, of_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj : (j : ℕ) + 1 = p.natDegree
  · simp only [hj, ↓reduceIte]
    have he : Polynomial.eval r p = 0 := hr
    rw [Polynomial.eval_eq_sum_range, sum_range_succ, hp.coeff_natDegree,
      ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * r ^ i)] at he
    have h2 : ∑ i : Fin p.natDegree, r ^ (i : ℕ) * -p.coeff i =
        -∑ i : Fin p.natDegree, p.coeff i * r ^ (i : ℕ) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    have h3 : r * r ^ (j : ℕ) = r ^ p.natDegree := by
      rw [← pow_succ', hj]
    rw [h2, h3]
    linear_combination -he
  · simp only [hj, ↓reduceIte]
    have hk : (j : ℕ) + 1 < p.natDegree := by
      have := j.isLt
      omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hk⟩]
    · simp only [↓reduceIte, mul_one]
      ring
    · intro i _ hi
      have hi' : (i : ℕ) ≠ (j : ℕ) + 1 := fun h => hi (Fin.ext h)
      simp only [hi', ↓reduceIte, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

end Math3.C1
