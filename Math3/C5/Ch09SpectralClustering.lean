/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Math3.Core

/-!
# C5 Chapter 9: Graph Laplacians and Spectral Clustering

The statements of Chapter 9 of C5 Data Analysis.

A similarity graph on the vertices `Fin n` is a real `n × n` matrix `W`, and the predicate
`IsSimilaritySpc W` says that it is symmetric, nonnegative and zero on the diagonal. The degrees,
the weights `w(A, B)` between two sets and the volumes are `degSpc`, `cutSpc` and `volSpc`. The
three Laplacians `L = D - W`, `L_sym = D^(-1/2) L D^(-1/2)` and `L_rw = D^(-1) L` are the matrices
`lapSpc`, `lapSymSpc` and `lapRwSpc`. The edges `w_ij > 0` form the simple graph `graphSpc W`,
whose reachability gives the connected components. Vectors are functions `Fin n → ℝ`, and the
quadratic form `fᵀ L f` is `f ⬝ᵥ (L *ᵥ f)`.

The book gets the second eigenvalues `λ₂(L)` and `λ₂(L_sym)` from the minimax principle as the
least Rayleigh quotients over the vectors orthogonal to the first eigenvector. Here
`lambda2LapSpc` and `lambda2SymSpc` are defined by these variational formulas.

These statements are not stated here: `thm:spc-perturbation` and `prop:spc-sweep`.
-/

namespace Math3.C5

open Finset Matrix

variable {n : ℕ}

/-! ### Similarity graphs -/

/-- **Definition (similarity graph).** A similarity graph on the vertices `V = {1, ..., n}` is a
symmetric matrix `W = (w_ij)` with `w_ij ≥ 0` and `w_ii = 0`. Vertices `i` and `j` are joined by
an edge of weight `w_ij` when `w_ij > 0`. The degree of `i` is `d_i = ∑_j w_ij`, and
`D = diag(d_1, ..., d_n)`. For sets `A, B ⊆ V`, `w(A, B) = ∑_{i ∈ A} ∑_{j ∈ B} w_ij` and
`vol A = ∑_{i ∈ A} d_i = w(A, V)`.

In Lean: the vertices are `Fin n`, and the degree, `w(A, B)` and the volume are `degSpc`,
`cutSpc` and `volSpc`. -/
@[book "def:spc-similarity-graph"]
def IsSimilaritySpc (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Wᵀ = W ∧ (∀ i j, 0 ≤ W i j) ∧ ∀ i, W i i = 0

/-- The degree `d_i = ∑_j w_ij` of the vertex `i`. -/
@[book "def:spc-similarity-graph"]
def degSpc (W : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ j, W i j

/-- The weight `w(A, B) = ∑_{i ∈ A} ∑_{j ∈ B} w_ij` between two sets of vertices. -/
@[book "def:spc-similarity-graph"]
def cutSpc (W : Matrix (Fin n) (Fin n) ℝ) (A B : Finset (Fin n)) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ B, W i j

/-- The volume `vol A = ∑_{i ∈ A} d_i` of a set of vertices. -/
@[book "def:spc-similarity-graph"]
def volSpc (W : Matrix (Fin n) (Fin n) ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ i ∈ A, degSpc W i

/-- The volume of `A` is `w(A, V)`. -/
theorem vol_eq_cut_spc (W : Matrix (Fin n) (Fin n) ℝ) (A : Finset (Fin n)) :
    volSpc W A = cutSpc W A univ :=
  rfl

/-- The simple graph of the edges `w_ij > 0` of a similarity graph. -/
def graphSpc (W : Matrix (Fin n) (Fin n) ℝ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => 0 < W i j

theorem graphSpc_adj (W : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (graphSpc W).Adj i j ↔ i ≠ j ∧ (0 < W i j ∨ 0 < W j i) :=
  SimpleGraph.fromRel_adj _ _ _

theorem symm_spc {W : Matrix (Fin n) (Fin n) ℝ} (hs : Wᵀ = W) (i j : Fin n) : W j i = W i j := by
  have h := congrFun (congrFun hs i) j
  rwa [transpose_apply] at h

theorem cut_comm_spc {W : Matrix (Fin n) (Fin n) ℝ} (hs : Wᵀ = W) (A B : Finset (Fin n)) :
    cutSpc W B A = cutSpc W A B := by
  rw [cutSpc, cutSpc]
  exact Finset.sum_comm.trans
    (sum_congr rfl fun i _ => sum_congr rfl fun j _ => symm_spc hs i j)

theorem cut_nonneg_spc {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsSimilaritySpc W)
    (A B : Finset (Fin n)) : 0 ≤ cutSpc W A B :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => hW.2.1 i j

theorem deg_nonneg_spc {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsSimilaritySpc W) (i : Fin n) :
    0 ≤ degSpc W i :=
  sum_nonneg fun j _ => hW.2.1 i j

/-- Exchanging the two indices of a double sum against a symmetric matrix. -/
theorem sum_swap_spc {W : Matrix (Fin n) (Fin n) ℝ} (hs : Wᵀ = W) (F : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, W i j * F i j = ∑ i, ∑ j, W i j * F j i := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [symm_spc hs i j]

/-! ### The three Laplacians -/

/-- **Definition (normalized Laplacians).** Let `W` be a similarity graph with all degrees
positive. Its Laplacian is `L = D - W`. Its normalized Laplacian and its random walk Laplacian
are `L_sym = D^(-1/2) L D^(-1/2) = I - D^(-1/2) W D^(-1/2)` and `L_rw = D^(-1) L = I - D^(-1) W`.

In Lean: the three matrices are defined for every `W`; the second forms are
`lapSym_eq_spc`. -/
@[book "def:spc-normalized-laplacian"]
def lapSpc (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (degSpc W) - W

/-- The diagonal entries `1 / √d_i` of `D^(-1/2)`. -/
noncomputable def isqrtDegSpc (W : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  (√(degSpc W i))⁻¹

/-- The normalized Laplacian `L_sym = D^(-1/2) L D^(-1/2)`. -/
@[book "def:spc-normalized-laplacian"]
noncomputable def lapSymSpc (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (isqrtDegSpc W) * lapSpc W * diagonal (isqrtDegSpc W)

/-- The random walk Laplacian `L_rw = D^(-1) L`. -/
@[book "def:spc-normalized-laplacian"]
noncomputable def lapRwSpc (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i => (degSpc W i)⁻¹) * lapSpc W

theorem sqrt_deg_ne_spc {W : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i, 0 < degSpc W i) (i : Fin n) :
    √(degSpc W i) ≠ 0 :=
  (Real.sqrt_pos.2 (hd i)).ne'

theorem isqrt_mul_sqrt_spc {W : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i, 0 < degSpc W i)
    (i : Fin n) : isqrtDegSpc W i * √(degSpc W i) = 1 :=
  inv_mul_cancel₀ (sqrt_deg_ne_spc hd i)

theorem isqrt_sq_mul_spc {W : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i, 0 < degSpc W i)
    (i : Fin n) : isqrtDegSpc W i * degSpc W i * isqrtDegSpc W i = 1 := by
  have hs := Real.mul_self_sqrt (hd i).le
  have h0 := sqrt_deg_ne_spc hd i
  rw [isqrtDegSpc]
  calc (√(degSpc W i))⁻¹ * degSpc W i * (√(degSpc W i))⁻¹
      = (√(degSpc W i))⁻¹ * (√(degSpc W i) * √(degSpc W i)) * (√(degSpc W i))⁻¹ := by rw [hs]
    _ = 1 := by field_simp

/-- The second forms `L_sym = I - D^(-1/2) W D^(-1/2)` and `L_rw = I - D^(-1) W` of the normalized
Laplacians of `def:spc-normalized-laplacian`. -/
theorem lapSym_eq_spc {W : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i, 0 < degSpc W i) :
    lapSymSpc W = 1 - diagonal (isqrtDegSpc W) * W * diagonal (isqrtDegSpc W) ∧
      lapRwSpc W = 1 - diagonal (fun i => (degSpc W i)⁻¹) * W := by
  constructor
  · rw [lapSymSpc, lapSpc, Matrix.mul_sub, Matrix.sub_mul, diagonal_mul_diagonal,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 2
    funext i
    exact isqrt_sq_mul_spc hd i
  · rw [lapRwSpc, lapSpc, Matrix.mul_sub, diagonal_mul_diagonal, ← diagonal_one]
    congr 2
    funext i
    exact inv_mul_cancel₀ (hd i).ne'

/-- Row `i` of `L f` is `∑_j w_ij (f_i - f_j)`. -/
theorem lap_mulVec_spc (W : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (i : Fin n) :
    (lapSpc W *ᵥ f) i = ∑ j, W i j * (f i - f j) := by
  rw [lapSpc, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
  simp only [degSpc, mulVec, dotProduct, sum_mul, mul_sub, sum_sub_distrib]

theorem dot_diag_spc (a f g : Fin n → ℝ) :
    f ⬝ᵥ (diagonal a *ᵥ g) = (diagonal a *ᵥ f) ⬝ᵥ g := by
  simp only [dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun i _ => by ring

theorem lapSym_mulVec_spc (W : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) :
    lapSymSpc W *ᵥ f =
      diagonal (isqrtDegSpc W) *ᵥ (lapSpc W *ᵥ (diagonal (isqrtDegSpc W) *ᵥ f)) := by
  rw [lapSymSpc, ← mulVec_mulVec, ← mulVec_mulVec]

theorem lapRw_mulVec_spc (W : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) :
    lapRwSpc W *ᵥ f = diagonal (fun i => (degSpc W i)⁻¹) *ᵥ (lapSpc W *ᵥ f) := by
  rw [lapRwSpc, ← mulVec_mulVec]

/-- The form of `L_sym` is the form of `L` at `D^(-1/2) f`. -/
theorem quad_sym_spc (W : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) :
    f ⬝ᵥ (lapSymSpc W *ᵥ f) =
      (diagonal (isqrtDegSpc W) *ᵥ f) ⬝ᵥ (lapSpc W *ᵥ (diagonal (isqrtDegSpc W) *ᵥ f)) := by
  rw [lapSym_mulVec_spc, dot_diag_spc]

/-! ### Quadratic forms -/

theorem quad_lap_aux_spc (W : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) :
    f ⬝ᵥ (lapSpc W *ᵥ f) = ∑ i, ∑ j, W i j * (f i * (f i - f j)) := by
  simp only [dotProduct, lap_mulVec_spc, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- **Proposition (quadratic forms).** For each `f ∈ ℝⁿ`,
`fᵀ L f = (1/2) ∑_{i, j} w_ij (f_i - f_j)²`. -/
@[book "prop:spc-quadratic-forms"]
theorem quad_lap_spc {W : Matrix (Fin n) (Fin n) ℝ} (hs : Wᵀ = W) (f : Fin n → ℝ) :
    f ⬝ᵥ (lapSpc W *ᵥ f) = 1 / 2 * ∑ i, ∑ j, W i j * (f i - f j) ^ 2 := by
  have e2 : ∑ i, ∑ j, W i j * (f i * (f i - f j)) = ∑ i, ∑ j, W i j * (f j * (f j - f i)) :=
    sum_swap_spc hs _
  have e3 : ∑ i, ∑ j, W i j * (f i - f j) ^ 2 =
      ∑ i, ∑ j, W i j * (f i * (f i - f j)) + ∑ i, ∑ j, W i j * (f j * (f j - f i)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [quad_lap_aux_spc, e3, ← e2]
  ring

/-- **Proposition (quadratic forms).** For each `f ∈ ℝⁿ`,
`fᵀ L_sym f = (1/2) ∑_{i, j} w_ij (f_i / √d_i - f_j / √d_j)²`. -/
@[book "prop:spc-quadratic-forms"]
theorem quad_lapSym_spc {W : Matrix (Fin n) (Fin n) ℝ} (hs : Wᵀ = W) (f : Fin n → ℝ) :
    f ⬝ᵥ (lapSymSpc W *ᵥ f) =
      1 / 2 * ∑ i, ∑ j, W i j * (f i / √(degSpc W i) - f j / √(degSpc W j)) ^ 2 := by
  rw [quad_sym_spc, quad_lap_spc hs]
  simp only [mulVec_diagonal, isqrtDegSpc, div_eq_inv_mul]

/-- The form of `L` lies between `0` and `2 ∑_i d_i f_i²`. -/
theorem quad_lap_bounds_spc {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsSimilaritySpc W)
    (f : Fin n → ℝ) :
    0 ≤ f ⬝ᵥ (lapSpc W *ᵥ f) ∧ f ⬝ᵥ (lapSpc W *ᵥ f) ≤ 2 * ∑ i, degSpc W i * f i ^ 2 := by
  obtain ⟨hs, hn, -⟩ := hW
  refine ⟨?_, ?_⟩
  · rw [quad_lap_spc hs]
    exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (hn i j) (sq_nonneg _))
  · have e2 : ∑ i, ∑ j, W i j * (f i * (f i + f j)) =
        ∑ i, ∑ j, W i j * (f j * (f j + f i)) := sum_swap_spc hs _
    have hQ : 0 ≤ ∑ i, ∑ j, W i j * (f i * (f i + f j)) := by
      have e3 : 2 * ∑ i, ∑ j, W i j * (f i * (f i + f j)) =
          ∑ i, ∑ j, W i j * (f i + f j) ^ 2 := by
        rw [two_mul]
        nth_rewrite 2 [e2]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      have : 0 ≤ ∑ i, ∑ j, W i j * (f i + f j) ^ 2 :=
        sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hn i j) (sq_nonneg _)
      linarith
    have hP : 2 * ∑ i, degSpc W i * f i ^ 2 =
        ∑ i, ∑ j, W i j * (f i * (f i - f j)) + ∑ i, ∑ j, W i j * (f i * (f i + f j)) := by
      simp only [degSpc, sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [quad_lap_aux_spc, hP]
    linarith

theorem dot_self_pos_spc {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (v i))
    (Ne.symm (mt dotProduct_self_eq_zero.1 hv))

theorem dot_self_eq_spc (v : Fin n → ℝ) : v ⬝ᵥ v = ∑ i, v i ^ 2 := by
  simp only [dotProduct, sq]

/-- With positive degrees, `∑_i d_i (v_i / √d_i)² = vᵀ v`. -/
theorem deg_isqrt_spc {W : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i, 0 < degSpc W i)
    (v : Fin n → ℝ) :
    ∑ i, degSpc W i * (diagonal (isqrtDegSpc W) *ᵥ v) i ^ 2 = v ⬝ᵥ v := by
  rw [dot_self_eq_spc]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]
  have h := isqrt_sq_mul_spc hd i
  calc degSpc W i * (isqrtDegSpc W i * v i) ^ 2
      = (isqrtDegSpc W i * degSpc W i * isqrtDegSpc W i) * v i ^ 2 := by ring
    _ = v i ^ 2 := by rw [h, one_mul]

/-! ### Properties of the three Laplacians -/

/-- A function that is equal at the two ends of each edge is equal at the two ends of each
walk. -/
theorem eq_of_reachable_spc {G : SimpleGraph (Fin n)} {g : Fin n → ℝ}
    (h : ∀ i j, G.Adj i j → g i = g j) {i j : Fin n} (hr : G.Reachable i j) : g i = g j := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons ha _ ih => exact (h _ _ ha).trans ih

/-- The null space of `L`: the functions constant on each connected component. -/
theorem lap_ker_spc {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsSimilaritySpc W) (f : Fin n → ℝ) :
    lapSpc W *ᵥ f = 0 ↔ ∀ i j, (graphSpc W).Reachable i j → f i = f j := by
  obtain ⟨hs, hn, -⟩ := hW
  constructor
  · intro h
    have hq : ∑ i, ∑ j, W i j * (f i - f j) ^ 2 = 0 := by
      have := quad_lap_spc hs f
      rw [h, dotProduct_zero] at this
      linarith
    have hterm : ∀ i j, W i j * (f i - f j) ^ 2 = 0 := by
      intro i j
      have h1 := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (hn i j) (sq_nonneg (f i - f j)))).1 hq i (mem_univ _)
      exact (sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (hn i j) (sq_nonneg (f i - f j)))).1 h1 j (mem_univ _)
    have hadj : ∀ i j, 0 < W i j → f i = f j := by
      intro i j hp
      rcases mul_eq_zero.1 (hterm i j) with h0 | h0
      · exact absurd h0 hp.ne'
      · exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)
    intro i j hr
    refine eq_of_reachable_spc (fun a b hab => ?_) hr
    rcases ((graphSpc_adj W a b).1 hab).2 with h1 | h1
    · exact hadj a b h1
    · exact (hadj b a h1).symm
  · intro h
    funext i
    rw [lap_mulVec_spc, Pi.zero_apply]
    refine sum_eq_zero fun j _ => ?_
    rcases (hn i j).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · by_cases hij : i = j
      · rw [hij, sub_self, mul_zero]
      · rw [h i j ((graphSpc_adj W i j).2 ⟨hij, Or.inl h0⟩).reachable, sub_self, mul_zero]

/-- The null space of `L_rw` is the null space of `L`. -/
theorem lapRw_ker_spc {W : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i, 0 < degSpc W i)
    (f : Fin n → ℝ) : lapRwSpc W *ᵥ f = 0 ↔ lapSpc W *ᵥ f = 0 := by
  rw [lapRw_mulVec_spc, funext_iff, funext_iff]
  refine forall_congr' fun i => ?_
  rw [mulVec_diagonal, Pi.zero_apply, mul_eq_zero, inv_eq_zero]
  exact or_iff_right (hd i).ne'

/-- The null space of `L_sym` is `D^(1/2)` times the null space of `L`. -/
theorem lapSym_ker_spc {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsSimilaritySpc W)
    (hd : ∀ i, 0 < degSpc W i) (f : Fin n → ℝ) :
    lapSymSpc W *ᵥ f = 0 ↔
      ∀ i j, (graphSpc W).Reachable i j → f i / √(degSpc W i) = f j / √(degSpc W j) := by
  have e : lapSymSpc W *ᵥ f = 0 ↔ lapSpc W *ᵥ (diagonal (isqrtDegSpc W) *ᵥ f) = 0 := by
    rw [lapSym_mulVec_spc, funext_iff, funext_iff]
    refine forall_congr' fun i => ?_
    rw [mulVec_diagonal, Pi.zero_apply, mul_eq_zero, isqrtDegSpc, inv_eq_zero]
    exact or_iff_right (sqrt_deg_ne_spc hd i)
  rw [e, lap_ker_spc hW]
  simp only [mulVec_diagonal, isqrtDegSpc, div_eq_inv_mul]

/-- **Theorem (properties of the three Laplacians).** Let `W` be a similarity graph with all
degrees positive.

1. `L` and `L_sym` are positive semidefinite.
2. For `λ ∈ ℝ` and `u ≠ 0`, these are equivalent: `L_rw u = λ u`;
   `L_sym (D^(1/2) u) = λ D^(1/2) u`; `L u = λ D u`. So `L_rw` has the eigenvalues of `L_sym`,
   all real and nonnegative.
3. `L 1 = 0`, `L_rw 1 = 0` and `L_sym D^(1/2) 1 = 0`.
4. Let the graph have the connected components `A_1, ..., A_k`. Then 0 is an eigenvalue of each
   of the three matrices with multiplicity `k`. The null space of `L` and of `L_rw` is spanned by
   the indicator vectors `1_{A_1}, ..., 1_{A_k}`, and that of `L_sym` by
   `D^(1/2) 1_{A_1}, ..., D^(1/2) 1_{A_k}`.

In Lean: part 1 does not need positive degrees. In part 2 the equivalences hold for every `u`, and
the eigenvalues are nonnegative for `u ≠ 0`. Part 4 describes the null spaces as the vectors `f`
that are constant on each connected component of `graphSpc W` (for `L` and `L_rw`), and the vectors
with `f_i / √d_i` constant on each component (for `L_sym`); these are the spans of the indicator
vectors.

Partial: That the eigenvalue `0` has the multiplicity `k`, the number of connected components, is
left out. -/
@[book "thm:spc-laplacians"]
theorem laplacians_spc {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsSimilaritySpc W)
    (hd : ∀ i, 0 < degSpc W i) :
    ((lapSpc W).PosSemidef ∧ (lapSymSpc W).PosSemidef) ∧
    (∀ (μ : ℝ) (u : Fin n → ℝ),
      (lapRwSpc W *ᵥ u = μ • u ↔
        lapSymSpc W *ᵥ (diagonal (fun i => √(degSpc W i)) *ᵥ u) =
          μ • (diagonal (fun i => √(degSpc W i)) *ᵥ u)) ∧
      (lapRwSpc W *ᵥ u = μ • u ↔ lapSpc W *ᵥ u = μ • (diagonal (degSpc W) *ᵥ u)) ∧
      (u ≠ 0 → lapRwSpc W *ᵥ u = μ • u → 0 ≤ μ)) ∧
    (lapSpc W *ᵥ (fun _ => 1) = 0 ∧ lapRwSpc W *ᵥ (fun _ => 1) = 0 ∧
      lapSymSpc W *ᵥ (diagonal (fun i => √(degSpc W i)) *ᵥ fun _ => 1) = 0) ∧
    (∀ f : Fin n → ℝ,
      (lapSpc W *ᵥ f = 0 ↔ ∀ i j, (graphSpc W).Reachable i j → f i = f j) ∧
      (lapRwSpc W *ᵥ f = 0 ↔ ∀ i j, (graphSpc W).Reachable i j → f i = f j) ∧
      (lapSymSpc W *ᵥ f = 0 ↔
        ∀ i j, (graphSpc W).Reachable i j → f i / √(degSpc W i) = f j / √(degSpc W j))) := by
  have hs := hW.1
  -- the matrices are symmetric
  have hLt : (lapSpc W)ᵀ = lapSpc W := by
    rw [lapSpc, transpose_sub, diagonal_transpose, hs]
  have hLh : (lapSpc W).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hLt]
  have hSh : (lapSymSpc W).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, lapSymSpc, transpose_mul,
      transpose_mul, diagonal_transpose, hLt, Matrix.mul_assoc]
  -- the eigenvector equations, row by row
  have hrw : ∀ (μ : ℝ) (u : Fin n → ℝ),
      lapRwSpc W *ᵥ u = μ • u ↔ lapSpc W *ᵥ u = μ • (diagonal (degSpc W) *ᵥ u) := by
    intro μ u
    rw [lapRw_mulVec_spc, funext_iff, funext_iff]
    refine forall_congr' fun i => ?_
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    rw [inv_mul_eq_iff_eq_mul₀ (hd i).ne']
    constructor <;> intro h <;> rw [h] <;> ring
  have hback : ∀ u : Fin n → ℝ,
      diagonal (isqrtDegSpc W) *ᵥ (diagonal (fun i => √(degSpc W i)) *ᵥ u) = u := by
    intro u
    funext i
    rw [mulVec_diagonal, mulVec_diagonal, ← mul_assoc, isqrt_mul_sqrt_spc hd, one_mul]
  have hsym : ∀ (μ : ℝ) (u : Fin n → ℝ),
      lapSymSpc W *ᵥ (diagonal (fun i => √(degSpc W i)) *ᵥ u) =
          μ • (diagonal (fun i => √(degSpc W i)) *ᵥ u) ↔
        lapSpc W *ᵥ u = μ • (diagonal (degSpc W) *ᵥ u) := by
    intro μ u
    rw [lapSym_mulVec_spc, hback, funext_iff, funext_iff]
    refine forall_congr' fun i => ?_
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, isqrtDegSpc]
    have h0 := sqrt_deg_ne_spc hd i
    have hss := Real.mul_self_sqrt (hd i).le
    have e : √(degSpc W i) * (μ * (√(degSpc W i) * u i)) = μ * (degSpc W i * u i) := by
      calc √(degSpc W i) * (μ * (√(degSpc W i) * u i))
          = μ * ((√(degSpc W i) * √(degSpc W i)) * u i) := by ring
        _ = μ * (degSpc W i * u i) := by rw [hss]
    rw [inv_mul_eq_iff_eq_mul₀ h0, e]
  refine ⟨⟨?_, ?_⟩, fun μ u => ⟨(hrw μ u).trans (hsym μ u).symm, hrw μ u, ?_⟩, ⟨?_, ?_, ?_⟩,
    fun f => ⟨lap_ker_spc hW f, (lapRw_ker_spc hd f).trans (lap_ker_spc hW f),
      lapSym_ker_spc hW hd f⟩⟩
  · refine PosSemidef.of_dotProduct_mulVec_nonneg hLh fun x => ?_
    rw [star_trivial]
    exact (quad_lap_bounds_spc hW x).1
  · refine PosSemidef.of_dotProduct_mulVec_nonneg hSh fun x => ?_
    rw [star_trivial, quad_sym_spc]
    exact (quad_lap_bounds_spc hW _).1
  · intro hu h
    rw [hrw] at h
    have hS : 0 < ∑ i, degSpc W i * u i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
      refine sum_pos' (fun j _ => mul_nonneg (hd j).le (sq_nonneg _)) ⟨i, mem_univ _, ?_⟩
      exact mul_pos (hd i) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))
    have hq : u ⬝ᵥ (lapSpc W *ᵥ u) = μ * ∑ i, degSpc W i * u i ^ 2 := by
      rw [h, dotProduct_smul, smul_eq_mul]
      congr 1
      simp only [dotProduct, mulVec_diagonal]
      exact sum_congr rfl fun i _ => by ring
    have h0 := (quad_lap_bounds_spc hW u).1
    rw [hq] at h0
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact h0) hS
  · funext i
    rw [lap_mulVec_spc, Pi.zero_apply]
    simp
  · rw [lapRw_mulVec_spc]
    funext i
    rw [mulVec_diagonal, lap_mulVec_spc, Pi.zero_apply]
    simp
  · rw [lapSym_mulVec_spc, hback]
    funext i
    rw [mulVec_diagonal, lap_mulVec_spc, Pi.zero_apply]
    simp

/-- **Proposition (the range of the spectra).** The eigenvalues of `L_sym` and of `L_rw` lie in
`[0, 2]`. The eigenvalues of `L` lie in `[0, 2 d_max]`, where `d_max` is the largest degree.

In Lean: the graph has all degrees positive, as in the setting of the section, and an eigenvalue
is a real `μ` with an eigenvector `v ≠ 0`. The largest degree is `⨆ i, d_i`. -/
@[book "prop:spc-spectrum-range"]
theorem spectrum_range_spc {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsSimilaritySpc W)
    (hd : ∀ i, 0 < degSpc W i) :
    (∀ (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 → lapSymSpc W *ᵥ v = μ • v → 0 ≤ μ ∧ μ ≤ 2) ∧
    (∀ (μ : ℝ) (u : Fin n → ℝ), u ≠ 0 → lapRwSpc W *ᵥ u = μ • u → 0 ≤ μ ∧ μ ≤ 2) ∧
    (∀ (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 → lapSpc W *ᵥ v = μ • v →
      0 ≤ μ ∧ μ ≤ 2 * ⨆ i, degSpc W i) := by
  have hsym : ∀ (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 → lapSymSpc W *ᵥ v = μ • v →
      0 ≤ μ ∧ μ ≤ 2 := by
    intro μ v hv h
    have hvv := dot_self_pos_spc hv
    have h1 : v ⬝ᵥ (lapSymSpc W *ᵥ v) = μ * (v ⬝ᵥ v) := by
      rw [h, dotProduct_smul, smul_eq_mul]
    have hb := quad_lap_bounds_spc hW (diagonal (isqrtDegSpc W) *ᵥ v)
    rw [← quad_sym_spc, h1, deg_isqrt_spc hd] at hb
    exact ⟨le_of_mul_le_mul_right (by rw [zero_mul]; exact hb.1) hvv,
      le_of_mul_le_mul_right hb.2 hvv⟩
  refine ⟨hsym, fun μ u hu h => ?_, fun μ v hv h => ?_⟩
  · have key := (laplacians_spc hW hd).2.1 μ u
    refine hsym μ _ ?_ (key.1.1 h)
    intro h0
    apply hu
    funext i
    have := congrFun h0 i
    rw [mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at this
    exact this.resolve_left (sqrt_deg_ne_spc hd i)
  · have hvv := dot_self_pos_spc hv
    have h1 : v ⬝ᵥ (lapSpc W *ᵥ v) = μ * (v ⬝ᵥ v) := by
      rw [h, dotProduct_smul, smul_eq_mul]
    have hb := quad_lap_bounds_spc hW v
    rw [h1] at hb
    have hM : ∑ i, degSpc W i * v i ^ 2 ≤ (⨆ i, degSpc W i) * (v ⬝ᵥ v) := by
      rw [dot_self_eq_spc, mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (le_ciSup (Set.finite_range _).bddAbove i) (sq_nonneg _)
    refine ⟨le_of_mul_le_mul_right (by rw [zero_mul]; exact hb.1) hvv,
      le_of_mul_le_mul_right ?_ hvv⟩
    nlinarith

/-! ### Cuts and their relaxations -/

/-- **Definition (ratio cut).** For a partition of `V` into nonempty sets `A_1, ..., A_k`, the
ratio cut is `RatioCut(A_1, ..., A_k) = ∑_{j = 1}^k w(A_j, Ā_j) / |A_j|`.

In Lean: the sum is defined for every family of `k` sets of vertices. -/
@[book "def:spc-ratio-cut"]
noncomputable def ratioCutSpc (W : Matrix (Fin n) (Fin n) ℝ) {k : ℕ}
    (A : Fin k → Finset (Fin n)) : ℝ :=
  ∑ j, cutSpc W (A j) (A j)ᶜ / (A j).card

/-- **Definition (normalized cut).** For a partition of `V` into sets `A_1, ..., A_k` of
positive volume, the normalized cut is `Ncut(A_1, ..., A_k) = ∑_{j = 1}^k w(A_j, Ā_j) / vol A_j`.

In Lean: the sum is defined for every family of `k` sets of vertices. -/
@[book "def:spc-normalized-cut"]
noncomputable def ncutSpc (W : Matrix (Fin n) (Fin n) ℝ) {k : ℕ}
    (A : Fin k → Finset (Fin n)) : ℝ :=
  ∑ j, cutSpc W (A j) (A j)ᶜ / volSpc W (A j)

theorem sum_ite_spc (A : Finset (Fin n)) (w : Fin n → ℝ) (a b : ℝ) :
    ∑ i, w i * (if i ∈ A then a else b) = (∑ i ∈ A, w i) * a + (∑ i ∈ Aᶜ, w i) * b := by
  rw [← sum_add_sum_compl A, sum_mul, sum_mul]
  congr 1
  · exact sum_congr rfl fun i hi => by simp only [hi, ↓reduceIte]
  · exact sum_congr rfl fun i hi => by simp only [mem_compl.1 hi, ↓reduceIte]

theorem sum_ite_one_spc (A : Finset (Fin n)) (a b : ℝ) :
    ∑ i, (if i ∈ A then a else b) = (A.card : ℝ) * a + (Aᶜ.card : ℝ) * b := by
  have h := sum_ite_spc A (fun _ => 1) a b
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  exact h

theorem sq_ite_spc (A : Finset (Fin n)) (a b : ℝ) (i : Fin n) :
    (if i ∈ A then a else b) ^ 2 = if i ∈ A then a ^ 2 else b ^ 2 := by
  split_ifs <;> rfl

theorem sum_ite_fun_spc (A : Finset (Fin n)) (w : Fin n → ℝ) (g : ℝ → ℝ) (a b : ℝ) :
    ∑ i, w i * g (if i ∈ A then a else b) = (∑ i ∈ A, w i) * g a + (∑ i ∈ Aᶜ, w i) * g b := by
  rw [← sum_add_sum_compl A, sum_mul, sum_mul]
  congr 1
  · exact sum_congr rfl fun i hi => by simp only [hi, ↓reduceIte]
  · exact sum_congr rfl fun i hi => by simp only [mem_compl.1 hi, ↓reduceIte]

/-- The form of `L` at a vector with the value `a` on `A` and `b` off `A`. -/
theorem two_value_quad_spc {W : Matrix (Fin n) (Fin n) ℝ} (hs : Wᵀ = W) (A : Finset (Fin n))
    (a b : ℝ) :
    (fun i => if i ∈ A then a else b) ⬝ᵥ (lapSpc W *ᵥ fun i => if i ∈ A then a else b) =
      (a - b) ^ 2 * cutSpc W A Aᶜ := by
  rw [quad_lap_spc hs]
  have hA : ∀ i ∈ A, ∑ j, W i j * ((if i ∈ A then a else b) - if j ∈ A then a else b) ^ 2 =
      (a - b) ^ 2 * ∑ j ∈ Aᶜ, W i j := by
    intro i hi
    simp only [hi, ↓reduceIte]
    refine (sum_ite_fun_spc A (W i) (fun x => (a - x) ^ 2) a b).trans ?_
    simp only [sub_self]
    ring
  have hAc : ∀ i ∈ Aᶜ, ∑ j, W i j * ((if i ∈ A then a else b) - if j ∈ A then a else b) ^ 2 =
      (a - b) ^ 2 * ∑ j ∈ A, W i j := by
    intro i hi
    have hi' := mem_compl.1 hi
    simp only [hi', ↓reduceIte]
    refine (sum_ite_fun_spc A (W i) (fun x => (b - x) ^ 2) a b).trans ?_
    simp only [sub_self]
    ring
  rw [← sum_add_sum_compl A, sum_congr rfl hA, sum_congr rfl hAc, ← mul_sum, ← mul_sum]
  have hc : ∑ i ∈ Aᶜ, ∑ j ∈ A, W i j = cutSpc W A Aᶜ := cut_comm_spc hs A Aᶜ
  rw [hc]
  unfold cutSpc
  ring

/-- The arithmetic of the two values `√(q/p)` and `-√(p/q)`. -/
theorem two_value_facts_spc {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p * √(q / p) + q * -√(p / q) = 0 ∧ p * √(q / p) ^ 2 + q * (-√(p / q)) ^ 2 = p + q ∧
      (√(q / p) - -√(p / q)) ^ 2 = (p + q) * (1 / p + 1 / q) := by
  have key : ∀ s t : ℝ, 0 < s → 0 < t →
      s ^ 2 * (t / s) + t ^ 2 * -(s / t) = 0 ∧
        s ^ 2 * (t / s) ^ 2 + t ^ 2 * (-(s / t)) ^ 2 = s ^ 2 + t ^ 2 ∧
        (t / s - -(s / t)) ^ 2 = (s ^ 2 + t ^ 2) * (1 / s ^ 2 + 1 / t ^ 2) := by
    intro s t hs ht
    have hs0 := hs.ne'
    have ht0 := ht.ne'
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  have h := key (√p) (√q) (Real.sqrt_pos.2 hp) (Real.sqrt_pos.2 hq)
  rwa [Real.sq_sqrt hp.le, Real.sq_sqrt hq.le, ← Real.sqrt_div' q hp.le,
    ← Real.sqrt_div' p hq.le] at h

/-- The vector `f` of the ratio cut relaxation: `√(|Ā| / |A|)` on `A` and `-√(|A| / |Ā|)` off
`A`. -/
noncomputable def ratioVecSpc (A : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ A then √((Aᶜ.card : ℝ) / A.card) else -√((A.card : ℝ) / Aᶜ.card)

/-- The second eigenvalue `λ₂(L)`, as the least value of `fᵀ L f / fᵀ f` over the vectors
`f ≠ 0` with `fᵀ 1 = 0` (the minimax principle). -/
noncomputable def lambda2LapSpc (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf ((fun f : Fin n → ℝ => f ⬝ᵥ (lapSpc W *ᵥ f) / (f ⬝ᵥ f)) ''
    {f | f ≠ 0 ∧ ∑ i, f i = 0})

/-- **Theorem (ratio cut relaxation).** Let `A ⊂ V` with `A ≠ ∅` and `Ā ≠ ∅`, and let
`f_i = √(|Ā| / |A|)` for `i ∈ A` and `f_i = -√(|A| / |Ā|)` for `i ∈ Ā`. Then `fᵀ 1 = 0`,
`‖f‖² = n` and `fᵀ L f = n RatioCut(A, Ā)`. So `RatioCut(A, Ā) ≥ λ₂(L)` for every such `A`.

In Lean: `λ₂(L)` is `lambda2LapSpc W`, the least Rayleigh quotient over `f ⊥ 1`.

Partial: That this least Rayleigh quotient is the second eigenvalue of `L`, which the book takes
from the minimax principle, is left out. -/
@[book "thm:spc-ratio-cut-relaxation"]
theorem ratio_cut_relaxation_spc {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsSimilaritySpc W)
    (A : Finset (Fin n)) (hA : A.Nonempty) (hA' : Aᶜ.Nonempty) :
    ∑ i, ratioVecSpc A i = 0 ∧ ratioVecSpc A ⬝ᵥ ratioVecSpc A = n ∧
      ratioVecSpc A ⬝ᵥ (lapSpc W *ᵥ ratioVecSpc A) = n * ratioCutSpc W ![A, Aᶜ] ∧
      lambda2LapSpc W ≤ ratioCutSpc W ![A, Aᶜ] := by
  have hp : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hq : (0 : ℝ) < Aᶜ.card := by exact_mod_cast hA'.card_pos
  have hn : (A.card : ℝ) + Aᶜ.card = n := by
    exact_mod_cast (card_add_card_compl A).trans (Fintype.card_fin n)
  obtain ⟨f1, f2, f3⟩ := two_value_facts_spc hp hq
  have hf : ∀ i, ratioVecSpc A i =
      if i ∈ A then √((Aᶜ.card : ℝ) / A.card) else -√((A.card : ℝ) / Aᶜ.card) := fun i => rfl
  have hsum : ∑ i, ratioVecSpc A i = 0 := by
    simp only [hf]
    rw [sum_ite_one_spc]
    exact f1
  have hdot : ratioVecSpc A ⬝ᵥ ratioVecSpc A = n := by
    rw [dot_self_eq_spc]
    simp only [hf, sq_ite_spc]
    rw [sum_ite_one_spc, f2, hn]
  have hrc : ratioCutSpc W ![A, Aᶜ] = cutSpc W A Aᶜ * (1 / A.card + 1 / Aᶜ.card) := by
    simp only [ratioCutSpc, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      compl_compl]
    rw [cut_comm_spc hW.1 A Aᶜ]
    ring
  have hquad : ratioVecSpc A ⬝ᵥ (lapSpc W *ᵥ ratioVecSpc A) = n * ratioCutSpc W ![A, Aᶜ] := by
    have hfun : ratioVecSpc A = fun i =>
        if i ∈ A then √((Aᶜ.card : ℝ) / A.card) else -√((A.card : ℝ) / Aᶜ.card) := rfl
    rw [hfun, two_value_quad_spc hW.1, f3, hrc, ← hn]
    ring
  refine ⟨hsum, hdot, hquad, ?_⟩
  have hn0 : (0 : ℝ) < n := by rw [← hn]; linarith
  have hne : ratioVecSpc A ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hdot
    linarith
  have hbdd : BddBelow ((fun f : Fin n → ℝ => f ⬝ᵥ (lapSpc W *ᵥ f) / (f ⬝ᵥ f)) ''
      {f | f ≠ 0 ∧ ∑ i, f i = 0}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f, -, rfl⟩
    refine div_nonneg (quad_lap_bounds_spc hW f).1 ?_
    rw [dot_self_eq_spc]
    exact sum_nonneg fun i _ => sq_nonneg _
  calc lambda2LapSpc W
      ≤ ratioVecSpc A ⬝ᵥ (lapSpc W *ᵥ ratioVecSpc A) / (ratioVecSpc A ⬝ᵥ ratioVecSpc A) :=
        csInf_le hbdd ⟨_, ⟨hne, hsum⟩, rfl⟩
    _ = ratioCutSpc W ![A, Aᶜ] := by
        rw [hquad, hdot]
        exact mul_div_cancel_left₀ _ hn0.ne'

/-- The vector `f` of the normalized cut relaxation: `√(vol Ā / vol A)` on `A` and
`-√(vol A / vol Ā)` off `A`. -/
noncomputable def ncutVecSpc (W : Matrix (Fin n) (Fin n) ℝ) (A : Finset (Fin n)) (i : Fin n) :
    ℝ :=
  if i ∈ A then √(volSpc W Aᶜ / volSpc W A) else -√(volSpc W A / volSpc W Aᶜ)

/-- The second eigenvalue `λ₂(L_sym)`, as the least Rayleigh quotient
`R(g) = gᵀ L g / gᵀ D g` over the vectors `g ≠ 0` with `gᵀ D 1 = 0`. -/
noncomputable def lambda2SymSpc (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf ((fun g : Fin n → ℝ => g ⬝ᵥ (lapSpc W *ᵥ g) / ∑ i, degSpc W i * g i ^ 2) ''
    {g | g ≠ 0 ∧ ∑ i, degSpc W i * g i = 0})

/-- **Theorem (normalized cut relaxation).** Let `A ⊂ V` with `vol A > 0` and `vol Ā > 0`, and
let `f_i = √(vol Ā / vol A)` for `i ∈ A` and `f_i = -√(vol A / vol Ā)` for `i ∈ Ā`. Then
`fᵀ D 1 = 0`, `fᵀ D f = vol V` and `fᵀ L f = vol V Ncut(A, Ā)`. So `Ncut(A, Ā) ≥ λ₂(L_sym)` for
every such `A`.

In Lean: `fᵀ D 1` and `fᵀ D f` are written as the sums `∑ d_i f_i` and `∑ d_i f_i²`, and
`λ₂(L_sym)` is `lambda2SymSpc W`, the least Rayleigh quotient of the book.

Partial: That this least Rayleigh quotient is the second eigenvalue of `L_sym`, which the book takes
from the minimax principle, is left out. -/
@[book "thm:spc-ncut-relaxation"]
theorem ncut_relaxation_spc {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsSimilaritySpc W)
    (A : Finset (Fin n)) (ha : 0 < volSpc W A) (hb : 0 < volSpc W Aᶜ) :
    ∑ i, degSpc W i * ncutVecSpc W A i = 0 ∧
      ∑ i, degSpc W i * ncutVecSpc W A i ^ 2 = volSpc W univ ∧
      ncutVecSpc W A ⬝ᵥ (lapSpc W *ᵥ ncutVecSpc W A) = volSpc W univ * ncutSpc W ![A, Aᶜ] ∧
      lambda2SymSpc W ≤ ncutSpc W ![A, Aᶜ] := by
  have hv : volSpc W A + volSpc W Aᶜ = volSpc W univ := sum_add_sum_compl A _
  obtain ⟨f1, f2, f3⟩ := two_value_facts_spc ha hb
  have hf : ∀ i, ncutVecSpc W A i =
      if i ∈ A then √(volSpc W Aᶜ / volSpc W A) else -√(volSpc W A / volSpc W Aᶜ) :=
    fun i => rfl
  have hsum : ∑ i, degSpc W i * ncutVecSpc W A i = 0 := by
    simp only [hf]
    rw [sum_ite_spc]
    exact f1
  have hsq : ∑ i, degSpc W i * ncutVecSpc W A i ^ 2 = volSpc W univ := by
    simp only [hf, sq_ite_spc]
    rw [sum_ite_spc]
    exact f2.trans hv
  have hnc : ncutSpc W ![A, Aᶜ] = cutSpc W A Aᶜ * (1 / volSpc W A + 1 / volSpc W Aᶜ) := by
    simp only [ncutSpc, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      compl_compl]
    rw [cut_comm_spc hW.1 A Aᶜ]
    ring
  have hquad : ncutVecSpc W A ⬝ᵥ (lapSpc W *ᵥ ncutVecSpc W A) =
      volSpc W univ * ncutSpc W ![A, Aᶜ] := by
    have hfun : ncutVecSpc W A = fun i =>
        if i ∈ A then √(volSpc W Aᶜ / volSpc W A) else -√(volSpc W A / volSpc W Aᶜ) := rfl
    rw [hfun, two_value_quad_spc hW.1, f3, hnc, ← hv]
    ring
  refine ⟨hsum, hsq, hquad, ?_⟩
  have hV : 0 < volSpc W univ := by rw [← hv]; linarith
  have hne : ncutVecSpc W A ≠ 0 := by
    intro h0
    rw [h0] at hsq
    have h00 : ∑ i : Fin n, degSpc W i * (0 : Fin n → ℝ) i ^ 2 = 0 := by simp
    linarith
  have hbdd : BddBelow ((fun g : Fin n → ℝ => g ⬝ᵥ (lapSpc W *ᵥ g) / ∑ i, degSpc W i * g i ^ 2) ''
      {g | g ≠ 0 ∧ ∑ i, degSpc W i * g i = 0}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, -, rfl⟩
    exact div_nonneg (quad_lap_bounds_spc hW g).1
      (sum_nonneg fun i _ => mul_nonneg (deg_nonneg_spc hW i) (sq_nonneg _))
  calc lambda2SymSpc W
      ≤ ncutVecSpc W A ⬝ᵥ (lapSpc W *ᵥ ncutVecSpc W A) /
          ∑ i, degSpc W i * ncutVecSpc W A i ^ 2 :=
        csInf_le hbdd ⟨_, ⟨hne, hsum⟩, rfl⟩
    _ = ncutSpc W ![A, Aᶜ] := by
        rw [hquad, hsq]
        exact mul_div_cancel_left₀ _ hV.ne'

/-! ### Conductance and the Cheeger inequality -/

/-- **Definition (conductance).** Let `W` be a similarity graph with all degrees positive. The
conductance of a set `S` with `∅ ≠ S ≠ V` is `φ(S) = w(S, S̄) / min(vol S, vol S̄)`.

In Lean: `φ(S)` is defined for every set `S`. -/
@[book "def:spc-conductance"]
noncomputable def conductanceSpc (W : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : ℝ :=
  cutSpc W S Sᶜ / min (volSpc W S) (volSpc W Sᶜ)

/-- **Definition (conductance).** The conductance of the graph is `φ(G) = min_S φ(S)` over the
sets `S` with `∅ ≠ S ≠ V`.

In Lean: the minimum is the infimum of the finite set of values; it is `0` when there are fewer
than two vertices. -/
@[book "def:spc-conductance"]
noncomputable def phiSpc (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf (conductanceSpc W '' {S | S.Nonempty ∧ Sᶜ.Nonempty})

/-- Each set `S` with `∅ ≠ S ≠ V` has `λ₂(L_sym) ≤ 2 φ(S)`. -/
theorem lambda2_le_conductance_spc {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsSimilaritySpc W)
    (hd : ∀ i, 0 < degSpc W i) (S : Finset (Fin n)) (h1 : S.Nonempty) (h2 : Sᶜ.Nonempty) :
    lambda2SymSpc W / 2 ≤ conductanceSpc W S := by
  have ha : 0 < volSpc W S := sum_pos (fun i _ => hd i) h1
  have hb : 0 < volSpc W Sᶜ := sum_pos (fun i _ => hd i) h2
  have hl := (ncut_relaxation_spc hW S ha hb).2.2.2
  have hnc : ncutSpc W ![S, Sᶜ] = cutSpc W S Sᶜ / volSpc W S + cutSpc W S Sᶜ / volSpc W Sᶜ := by
    simp only [ncutSpc, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      compl_compl]
    rw [cut_comm_spc hW.1 S Sᶜ]
  have hm : 0 < min (volSpc W S) (volSpc W Sᶜ) := lt_min ha hb
  have hc := cut_nonneg_spc hW S Sᶜ
  have e1 : cutSpc W S Sᶜ / volSpc W S ≤ cutSpc W S Sᶜ / min (volSpc W S) (volSpc W Sᶜ) :=
    div_le_div_of_nonneg_left hc hm (min_le_left _ _)
  have e2 : cutSpc W S Sᶜ / volSpc W Sᶜ ≤ cutSpc W S Sᶜ / min (volSpc W S) (volSpc W Sᶜ) :=
    div_le_div_of_nonneg_left hc hm (min_le_right _ _)
  unfold conductanceSpc
  linarith [hl, hnc, e1, e2]

/-- **Lemma (the easy half).** `λ₂(L_sym) ≤ 2 φ(G)`.

In Lean: the graph has at least two vertices and all degrees positive, as in the setting of the
section. Here `λ₂(L_sym)` is `lambda2SymSpc W`, the least Rayleigh quotient of the book.

Partial: That this least Rayleigh quotient is the second eigenvalue of `L_sym`, which the book takes
from the minimax principle, is left out. -/
@[book "lem:spc-cheeger-easy"]
theorem cheeger_easy_spc {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsSimilaritySpc W)
    (hd : ∀ i, 0 < degSpc W i) (hn : 2 ≤ n) : lambda2SymSpc W ≤ 2 * phiSpc W := by
  have hset : ({S | S.Nonempty ∧ Sᶜ.Nonempty} : Set (Finset (Fin n))).Nonempty := by
    refine ⟨{⟨0, by omega⟩}, singleton_nonempty _, ⟨⟨1, by omega⟩, ?_⟩⟩
    simp [Fin.ext_iff]
  have h := le_csInf (hset.image (conductanceSpc W)) (by
    rintro _ ⟨S, ⟨h1, h2⟩, rfl⟩
    exact lambda2_le_conductance_spc hW hd S h1 h2)
  unfold phiSpc
  linarith

/-- **Theorem (Cheeger inequality).** Let `W` be a similarity graph with all degrees positive,
and let `λ₂ = λ₂(L_sym)`. Then `λ₂ / 2 ≤ φ(G) ≤ √(2 λ₂)`. Moreover, let `g` be an eigenvector of
`L_rw` for `λ₂` with `gᵀ D 1 = 0`, and order the vertices so that `g_{v_1} ≤ ... ≤ g_{v_n}`. Then
one of the sets `{v_1, ..., v_j}` with `1 ≤ j < n` has conductance at most `√(2 λ₂)`.

In Lean: the lower bound `λ₂ / 2 ≤ φ(G)`, for a graph with at least two vertices.

Partial: The upper bound `φ(G) ≤ √(2 λ₂)` and the sweep over the sets `{v₁, …, v_j}` are left
out. -/
theorem cheeger_lower_spc {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsSimilaritySpc W)
    (hd : ∀ i, 0 < degSpc W i) (hn : 2 ≤ n) : lambda2SymSpc W / 2 ≤ phiSpc W := by
  have h := cheeger_easy_spc hW hd hn
  linarith

/-! ### The spectral embedding and the ideal case -/

/-- **Definition (spectral embedding).** Let `W` be a similarity graph with all degrees
positive, and let `λ_k < λ_{k+1}` for `L_sym`. Let `U` be an `n × k` matrix with orthonormal
columns that are eigenvectors of `L_sym` for `λ_1, ..., λ_k`, and let `u_iᵀ` be row `i` of `U`.
The spectral embedding maps vertex `i` to `t_i = u_i / ‖u_i‖`, or to `t_i = 0` when `u_i = 0`.

In Lean: the map `embedSpc U` is defined for every matrix `U`; the conditions on `U` are
`IsEigenFrameSpc`. -/
@[book "def:spc-embedding"]
noncomputable def embedSpc {k : ℕ} (U : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) : Fin k → ℝ :=
  (√(∑ j, U i j ^ 2))⁻¹ • fun j => U i j

/-- The conditions of the spectral embedding on `U`: the columns are orthonormal eigenvectors of
`L_sym` for `μ_1, ..., μ_k`, and every eigenvector orthogonal to them has a larger eigenvalue
than all the `μ_j`. This says that the `μ_j` are `λ_1, ..., λ_k` and that `λ_k < λ_{k+1}`. -/
@[book "def:spc-embedding"]
def IsEigenFrameSpc (W : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (U : Matrix (Fin n) (Fin k) ℝ)
    (μ : Fin k → ℝ) : Prop :=
  Uᵀ * U = 1 ∧ lapSymSpc W * U = U * diagonal μ ∧
    ∀ (ν : ℝ) (v : Fin n → ℝ), v ≠ 0 → lapSymSpc W *ᵥ v = ν • v → Uᵀ *ᵥ v = 0 → ∀ j, μ j < ν

/-- The set `A_j = {i : c i = j}` of a labelling `c` of the vertices. -/
def compSetSpc {k : ℕ} (c : Fin n → Fin k) (j : Fin k) : Finset (Fin n) :=
  univ.filter fun i => c i = j

/-- The matrix `Z` with the columns `z_j = D^(1/2) 1_{A_j} / √(vol A_j)`. -/
noncomputable def idealZSpc (W : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (c : Fin n → Fin k) :
    Matrix (Fin n) (Fin k) ℝ :=
  of fun i j => if c i = j then √(degSpc W i) / √(volSpc W (compSetSpc c j)) else 0

/-- **Theorem (spectral clustering in the ideal case).** Let the similarity graph have the
connected components `A_1, ..., A_k` and all degrees positive. Let `U` be an `n × k` matrix whose
orthonormal columns span the null space of `L_sym`, and let `Z` have the columns
`z_j = D^(1/2) 1_{A_j} / √(vol A_j)`.

1. `U = Z Q` for an orthogonal `k × k` matrix `Q`.
2. Let `q_jᵀ` be row `j` of `Q`. For `i ∈ A_j`, `u_i = √(d_i / vol A_j) q_j` and `t_i = q_j`. So
   the embedding maps each component to one point, and the `k` points are orthonormal.
3. Each run of k-means with k-means++ seeding on `t_1, ..., t_n` returns the components as its
   clusters.

In Lean: the components are given by a labelling `c` onto `Fin k` with `c i = c i'` exactly when `i`
and `i'` are joined by a walk, and `A_j = {i : c i = j}`. The hypothesis on `U` is that its `k`
columns are orthonormal and lie in the null space of `L_sym`, which the book's `U` satisfies. The
conclusion adds that `Z` has orthonormal columns; the rows of `Q` are orthonormal by `Q Qᵀ = 1`.

Partial: Part 3, that k-means with k-means++ seeding returns the components, is left out. -/
@[book "thm:spc-ideal"]
theorem ideal_spc {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsSimilaritySpc W)
    (hd : ∀ i, 0 < degSpc W i) {k : ℕ} (c : Fin n → Fin k) (hc : Function.Surjective c)
    (hcomp : ∀ i i', c i = c i' ↔ (graphSpc W).Reachable i i')
    (U : Matrix (Fin n) (Fin k) ℝ) (hU : Uᵀ * U = 1) (hker : lapSymSpc W * U = 0) :
    (idealZSpc W c)ᵀ * idealZSpc W c = 1 ∧
    ∃ Q : Matrix (Fin k) (Fin k) ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ U = idealZSpc W c * Q ∧
      (∀ i j, U i j = √(degSpc W i / volSpc W (compSetSpc c (c i))) * Q (c i) j) ∧
      ∀ i, embedSpc U i = Q (c i) := by
  set Z := idealZSpc W c with hZ
  have hv : ∀ j, (compSetSpc c j).Nonempty → 0 < volSpc W (compSetSpc c j) :=
    fun j h => sum_pos (fun i _ => hd i) h
  have hvi : ∀ i, 0 < volSpc W (compSetSpc c (c i)) :=
    fun i => hv _ ⟨i, by simp [compSetSpc]⟩
  have hvi0 : ∀ i, √(volSpc W (compSetSpc c (c i))) ≠ 0 :=
    fun i => (Real.sqrt_pos.2 (hvi i)).ne'
  -- the columns of `U` lie in the null space
  have hcol : ∀ j', lapSymSpc W *ᵥ (fun i => U i j') = 0 := by
    intro j'
    funext i
    have := congrFun (congrFun hker i) j'
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  have hrow : ∀ i i' j', c i' = c i →
      U i' j' = √(degSpc W i') * (U i j' / √(degSpc W i)) := by
    intro i i' j' h
    have h1 := (lapSym_ker_spc hW hd _).1 (hcol j') i' i ((hcomp i' i).1 h)
    beta_reduce at h1
    rw [← h1]
    field_simp [sqrt_deg_ne_spc hd i']
  -- `Zᵀ U` in the row of a component
  have hZU : ∀ i j', (Zᵀ * U) (c i) j' =
      U i j' / √(degSpc W i) * √(volSpc W (compSetSpc c (c i))) := by
    intro i j'
    have hvs := Real.mul_self_sqrt (hvi i).le
    have hterm : ∀ i' ∈ compSetSpc c (c i),
        √(degSpc W i') / √(volSpc W (compSetSpc c (c i))) * U i' j' =
          degSpc W i' * (U i j' / √(degSpc W i) / √(volSpc W (compSetSpc c (c i)))) := by
      intro i' hi'
      rw [hrow i i' j' (mem_filter.1 hi').2]
      calc √(degSpc W i') / √(volSpc W (compSetSpc c (c i))) *
            (√(degSpc W i') * (U i j' / √(degSpc W i)))
          = (√(degSpc W i') * √(degSpc W i')) *
              (U i j' / √(degSpc W i) / √(volSpc W (compSetSpc c (c i)))) := by ring
        _ = degSpc W i' * (U i j' / √(degSpc W i) / √(volSpc W (compSetSpc c (c i)))) := by
          rw [Real.mul_self_sqrt (hd i').le]
    rw [Matrix.mul_apply]
    simp only [transpose_apply, hZ, idealZSpc, of_apply, ite_mul, zero_mul]
    rw [← sum_filter]
    change ∑ i' ∈ compSetSpc c (c i), _ = _
    rw [sum_congr rfl hterm, ← sum_mul]
    change volSpc W (compSetSpc c (c i)) * _ = _
    calc volSpc W (compSetSpc c (c i)) *
          (U i j' / √(degSpc W i) / √(volSpc W (compSetSpc c (c i))))
        = (√(volSpc W (compSetSpc c (c i))) * √(volSpc W (compSetSpc c (c i)))) *
          (U i j' / √(degSpc W i) / √(volSpc W (compSetSpc c (c i)))) := by rw [hvs]
      _ = U i j' / √(degSpc W i) * √(volSpc W (compSetSpc c (c i))) := by
          field_simp [hvi0 i]
  -- `U = Z (Zᵀ U)`
  have hentry : ∀ (M : Matrix (Fin k) (Fin k) ℝ) i j', (Z * M) i j' =
      √(degSpc W i) / √(volSpc W (compSetSpc c (c i))) * M (c i) j' := by
    intro M i j'
    rw [Matrix.mul_apply, sum_eq_single (c i)]
    · simp only [hZ, idealZSpc, of_apply, ↓reduceIte]
    · intro j _ hj
      simp only [hZ, idealZSpc, of_apply, Ne.symm hj, ↓reduceIte, zero_mul]
    · intro h
      exact absurd (mem_univ _) h
  have hUZ : U = Z * (Zᵀ * U) := by
    ext i j'
    rw [hentry, hZU]
    field_simp [sqrt_deg_ne_spc hd i, hvi0 i]
  have hQ : (Zᵀ * U)ᵀ * (Zᵀ * U) = 1 := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← hUZ, hU]
  have hQQ : (Zᵀ * U) * (Zᵀ * U)ᵀ = 1 := mul_eq_one_comm.1 hQ
  have hUi : ∀ i j, U i j = √(degSpc W i / volSpc W (compSetSpc c (c i))) * (Zᵀ * U) (c i) j := by
    intro i j
    rw [Real.sqrt_div' _ (hvi i).le]
    exact (congrFun (congrFun hUZ i) j).trans (hentry _ i j)
  have hZtZ : Zᵀ * Z = 1 := by
    ext j j'
    rw [Matrix.mul_apply]
    simp only [transpose_apply, hZ, idealZSpc, of_apply]
    by_cases h : j = j'
    · subst h
      rw [Matrix.one_apply_eq]
      obtain ⟨i0, hi0⟩ := hc j
      have hvj := hv j ⟨i0, by simp [compSetSpc, hi0]⟩
      calc ∑ i, (if c i = j then √(degSpc W i) / √(volSpc W (compSetSpc c j)) else 0) *
            (if c i = j then √(degSpc W i) / √(volSpc W (compSetSpc c j)) else 0)
          = ∑ i, if c i = j then degSpc W i / volSpc W (compSetSpc c j) else 0 := by
            refine sum_congr rfl fun i _ => ?_
            split_ifs
            · rw [div_mul_div_comm, Real.mul_self_sqrt (hd i).le, Real.mul_self_sqrt hvj.le]
            · rw [zero_mul]
        _ = 1 := by
            rw [← sum_filter, ← sum_div]
            exact div_self hvj.ne'
    · rw [Matrix.one_apply_ne h]
      refine sum_eq_zero fun i _ => ?_
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) h
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
  refine ⟨hZtZ, Zᵀ * U, hQ, hQQ, hUZ, hUi, fun i => ?_⟩
  have hr : 0 < √(degSpc W i / volSpc W (compSetSpc c (c i))) :=
    Real.sqrt_pos.2 (div_pos (hd i) (hvi i))
  have hrow1 : ∑ j, (Zᵀ * U) (c i) j * (Zᵀ * U) (c i) j = 1 := by
    have h := congrFun (congrFun hQQ (c i)) (c i)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simpa only [transpose_apply] using h
  have hsum : ∑ j, U i j ^ 2 = √(degSpc W i / volSpc W (compSetSpc c (c i))) ^ 2 := by
    simp only [hUi i]
    calc ∑ j, (√(degSpc W i / volSpc W (compSetSpc c (c i))) * (Zᵀ * U) (c i) j) ^ 2
        = √(degSpc W i / volSpc W (compSetSpc c (c i))) ^ 2 *
            ∑ j, (Zᵀ * U) (c i) j * (Zᵀ * U) (c i) j := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [hrow1, mul_one]
  funext j
  simp only [embedSpc, hsum, Real.sqrt_sq hr.le, Pi.smul_apply, smul_eq_mul]
  rw [hUi i j, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

end Math3.C5
