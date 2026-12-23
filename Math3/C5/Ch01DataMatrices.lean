/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.Order.Floor
import Math3.Core

/-!
# C5 Chapter 1: Data as Matrices

The statements of Chapter 1 of C5 Data Analysis. A data matrix with `n` items and `p` variables
is a real matrix `X : Matrix (Fin n) (Fin p) ℝ`, and its row `X i` is the item `i` as a vector
`Fin p → ℝ`. The column means are `meanDmx X`, the centred data is `centredDmx X`, and the sample
covariance matrix is `covDmx X = X_cᵀ X_c / (n - 1)`. A categorical variable with `k` levels is a
map `Fin n → Fin k`. Distances between rows use the dot product `⬝ᵥ`, so the Euclidean norm of
`v` is `√(v ⬝ᵥ v)`. The unit ball of `ℝ^d` is the ball of `EuclideanSpace ℝ (Fin d)`, with
Lebesgue measure `volume`.

These statements are not stated here: the mechanisms of missing data
`def:dmx-missing-mechanisms` and the concentration of distances `thm:dmx-distance-concentration`.
-/

namespace Math3.C5

open Finset Matrix Filter Topology Real

/-! ### Variables and encodings -/

/-- Let a categorical variable take values in a set of `k` levels `{1, …, k}`, and let `c_i` be
its value for item `i`. The one-hot encoding of the variable is the matrix `E ∈ {0, 1}^{n × k}`
with `e_{ij} = 1` if `c_i = j` and `e_{ij} = 0` otherwise.

In Lean: the levels are `Fin k`, and the variable is a map `c : Fin n → Fin k`. -/
@[book "def:dmx-one-hot"]
noncomputable def oneHotDmx {n k : ℕ} (c : Fin n → Fin k) : Matrix (Fin n) (Fin k) ℝ :=
  of fun i j => if c i = j then 1 else 0

/-- Each row of a one-hot encoding sums to 1. -/
theorem oneHotDmx_sum {n k : ℕ} (c : Fin n → Fin k) (i : Fin n) : ∑ j, oneHotDmx c i j = 1 := by
  simp [oneHotDmx]

/-- Two matrices with the same rows, each a product of the other with a matrix on the right,
have the same rank. -/
theorem rank_eq_of_factor_dmx {n k l : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    {B : Matrix (Fin n) (Fin l) ℝ} (M : Matrix (Fin l) (Fin k) ℝ) (N : Matrix (Fin k) (Fin l) ℝ)
    (hA : A = B * M) (hB : B = A * N) : A.rank = B.rank :=
  le_antisymm (by rw [hA]; exact rank_mul_le_left _ _) (by rw [hB]; exact rank_mul_le_left _ _)

/-- A one-hot encoding in which each level occurs has rank `k`. -/
theorem oneHotDmx_rank {n k : ℕ} (c : Fin n → Fin k) (hc : Function.Surjective c) :
    (oneHotDmx c).rank = k := by
  choose s hs using hc
  refine le_antisymm (oneHotDmx c).rank_le_width ?_
  have h1 : (of fun j i => if i = s j then (1 : ℝ) else 0) * oneHotDmx c = 1 := by
    ext j j'
    rw [Matrix.mul_apply, Finset.sum_eq_single (s j)]
    · simp [oneHotDmx, Matrix.one_apply, hs]
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have := rank_mul_le_right (of fun j i => if i = s j then (1 : ℝ) else 0) (oneHotDmx c)
  rwa [h1, rank_one, Fintype.card_fin] at this

/-- Let `E ∈ {0, 1}^{n × k}` be a one-hot encoding in which each of the `k` levels occurs at
least once. Then `E` has rank `k`, and the matrix `[1 E]` with `k + 1` columns also has rank `k`.
If we delete any one column of `E`, the matrix `[1 E']` that remains has rank `k`, so its `k`
columns are independent.

In Lean: the first two claims. The matrix `[1 E]` has the rows `Fin.cons 1 (E i)`. The claim on
`[1 E']` is `one_hot_rank_delete_dmx`. -/
@[book "prop:dmx-one-hot-rank"]
theorem one_hot_rank_dmx {n k : ℕ} (c : Fin n → Fin k) (hc : Function.Surjective c) :
    (oneHotDmx c).rank = k ∧
      (of fun i => Fin.cons 1 (oneHotDmx c i) : Matrix (Fin n) (Fin (k + 1)) ℝ).rank = k := by
  refine ⟨oneHotDmx_rank c hc, Eq.trans (rank_eq_of_factor_dmx (B := oneHotDmx c)
    (of fun j l => (Fin.cons 1 fun j' => if j = j' then 1 else 0 : Fin (k + 1) → ℝ) l)
    (of fun l j => (Fin.cons 0 fun j' => if j' = j then 1 else 0 : Fin (k + 1) → ℝ) l) ?_ ?_)
    (oneHotDmx_rank c hc)⟩
  · ext i l
    refine Fin.cases ?_ (fun j' => ?_) l
    · simp [Matrix.mul_apply, oneHotDmx_sum]
    · simp [Matrix.mul_apply]
  · ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- The last claim of `prop:dmx-one-hot-rank`: for `k + 1` levels that all occur, delete the
column `j₀` of `E`. The matrix `[1 E']`, whose columns are the column of ones and the columns
`j₀.succAbove j` of `E`, has rank `k + 1`, the number of its columns. -/
@[book "prop:dmx-one-hot-rank"]
theorem one_hot_rank_delete_dmx {n k : ℕ} (c : Fin n → Fin (k + 1)) (hc : Function.Surjective c)
    (j₀ : Fin (k + 1)) :
    (of fun i => Fin.cons 1 fun j => oneHotDmx c i (j₀.succAbove j) :
      Matrix (Fin n) (Fin (k + 1)) ℝ).rank = k + 1 := by
  refine Eq.trans (rank_eq_of_factor_dmx (B := oneHotDmx c)
    (of fun j l => (Fin.cons 1 fun j' => if j = j₀.succAbove j' then 1 else 0 :
      Fin (k + 1) → ℝ) l)
    (of fun l j => (Fin.cons (if j = j₀ then 1 else 0) fun j' => if j = j₀ then -1 else
      if j = j₀.succAbove j' then 1 else 0 : Fin (k + 1) → ℝ) l) ?_ ?_) (oneHotDmx_rank c hc)
  · ext i l
    refine Fin.cases ?_ (fun j' => ?_) l
    · simp [Matrix.mul_apply, oneHotDmx_sum]
    · simp [Matrix.mul_apply]
  · ext i j
    by_cases hj : j = j₀
    · subst hj
      have h := oneHotDmx_sum c i
      rw [Fin.sum_univ_succAbove _ j] at h
      simp [Matrix.mul_apply, Fin.sum_univ_succ]
      linarith
    · obtain ⟨j'', rfl⟩ := Fin.exists_succAbove_eq hj
      simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-! ### Centring, scaling and correlation -/

/-- The column means `x̄ = (1/n) Xᵀ 1` of a data matrix. -/
noncomputable def meanDmx {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Fin p → ℝ :=
  fun j => (∑ i, X i j) / n

/-- The centred data `X_c = X - 1 x̄ᵀ`. -/
noncomputable def centredDmx {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  X - of fun _ j => meanDmx X j

/-- The sample covariance matrix `S = X_cᵀ X_c / (n - 1)`. -/
noncomputable def covDmx {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ((n : ℝ) - 1)⁻¹ • ((centredDmx X)ᵀ * centredDmx X)

/-- The column standard deviations `s_j = √(s_jj)`. -/
noncomputable def sdDmx {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Fin p → ℝ :=
  fun j => √(covDmx X j j)

/-- The centring matrix `I - (1/n) 1 1ᵀ` turns `X` into `X_c`. -/
theorem centredDmx_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    centredDmx X = (1 - of fun _ _ => (n : ℝ)⁻¹) * X := by
  rw [Matrix.sub_mul, Matrix.one_mul]
  ext i j
  simp [centredDmx, meanDmx, Matrix.mul_apply, Finset.mul_sum, div_eq_inv_mul]

/-- The centring matrix is idempotent. -/
theorem centring_idem_dmx (n : ℕ) :
    ((1 - of fun _ _ => (n : ℝ)⁻¹) * (1 - of fun _ _ => (n : ℝ)⁻¹) :
      Matrix (Fin n) (Fin n) ℝ) = 1 - of fun _ _ => (n : ℝ)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    have hJ : (of fun _ _ => (n : ℝ)⁻¹ : Matrix (Fin n) (Fin n) ℝ) * of (fun _ _ => (n : ℝ)⁻¹) =
        of fun _ _ => (n : ℝ)⁻¹ := by
      ext i j
      simp [Matrix.mul_apply]
      field_simp
    rw [sub_mul, one_mul, mul_sub, mul_one, hJ, sub_self, sub_zero]

/-- The centring matrix sends a matrix with equal rows to 0. -/
theorem centring_const_dmx {n p : ℕ} (b : Fin p → ℝ) :
    (1 - of fun _ _ => (n : ℝ)⁻¹ : Matrix (Fin n) (Fin n) ℝ) *
      (of fun _ j => b j : Matrix (Fin n) (Fin p) ℝ) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero]
    ext i j
    simp only [of_apply, Matrix.mul_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp

theorem centredDmx_mul {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (M : Matrix (Fin p) (Fin q) ℝ) :
    centredDmx (X * M) = centredDmx X * M := by
  rw [centredDmx_eq, centredDmx_eq, Matrix.mul_assoc]

theorem centredDmx_affine {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ) (b : Fin q → ℝ) :
    centredDmx (X * M + of fun _ j => b j) = centredDmx X * M := by
  rw [centredDmx_eq, centredDmx_eq, Matrix.mul_add, centring_const_dmx, add_zero,
    Matrix.mul_assoc]

theorem centredDmx_centredDmx {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    centredDmx (centredDmx X) = centredDmx X := by
  rw [centredDmx_eq, centredDmx_eq, ← Matrix.mul_assoc, centring_idem_dmx]

theorem meanDmx_centredDmx {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    meanDmx (centredDmx X) = 0 := by
  ext j
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [meanDmx]
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [meanDmx, centredDmx, Matrix.sub_apply, of_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply]
    rw [mul_div_cancel₀ _ hn', sub_self, zero_div]

theorem covDmx_mul {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (M : Matrix (Fin p) (Fin q) ℝ) :
    covDmx (X * M) = Mᵀ * covDmx X * M := by
  simp only [covDmx, centredDmx_mul, transpose_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]

theorem covDmx_affine {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (M : Matrix (Fin p) (Fin q) ℝ)
    (b : Fin q → ℝ) : covDmx (X * M + of fun _ j => b j) = Mᵀ * covDmx X * M := by
  simp only [covDmx, centredDmx_affine, transpose_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]

theorem covDmx_centredDmx {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    covDmx (centredDmx X) = covDmx X := by
  simp only [covDmx, centredDmx_centredDmx]

/-- The sample covariance matrix is positive semidefinite, by
`Matrix.posSemidef_conjTranspose_mul_self`. -/
theorem covDmx_posSemidef {n p : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin p) ℝ) :
    (covDmx X).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (centredDmx X)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact h.smul (inv_nonneg.2 (by linarith))

/-- Let `X ∈ ℝ^{n × p}` have mean `x̄` and column standard deviations `s_1, …, s_p`, all
positive. The standardized data is the matrix `Z = X_c D_s⁻¹`, with
`z_{ij} = (x_{ij} - x̄_j) / s_j`. The entry `z_{ij}` is the z-score of item `i` in variable `j`.

In Lean: `D_s` is `diagonal (sdDmx X)`. -/
@[book "def:dmx-standardized"]
noncomputable def standardizedDmx {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  centredDmx X * diagonal fun j => (sdDmx X j)⁻¹

/-- Let `S` be the sample covariance matrix of `X`, with positive diagonal. The sample
correlation matrix of `X` is `R = D_s⁻¹ S D_s⁻¹`, with `r_{jk} = s_{jk} / (s_j s_k)`.

In Lean: `R` is a function of the matrix `S`, with `s_j = √(s_jj)`. -/
@[book "def:dmx-correlation-matrix"]
noncomputable def correlationDmx {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  of fun j k => S j k / (√(S j j) * √(S k k))

/-- Let `X ∈ ℝ^{n × p}` have positive column standard deviations.

1. The sample covariance matrix of `Z` is the sample correlation matrix `R` of `X`.
2. Let `A` be a diagonal matrix with positive diagonal, let `c ∈ ℝ^p`, and let
`Y = XA + 1 cᵀ`. Then `S_Y = A S_X A` and `R_Y = R_X`.

In Lean: `A = diagonal a`. The claims hold without the hypothesis on the standard deviations,
since `x / 0 = 0` in Lean. -/
@[book "prop:dmx-correlation-scaling"]
theorem correlation_scaling_dmx {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (a c : Fin p → ℝ)
    (ha : ∀ j, 0 < a j) :
    covDmx (standardizedDmx X) = correlationDmx (covDmx X) ∧
      covDmx (X * diagonal a + of fun _ j => c j) = diagonal a * covDmx X * diagonal a ∧
      correlationDmx (covDmx (X * diagonal a + of fun _ j => c j)) =
        correlationDmx (covDmx X) := by
  have hY : covDmx (X * diagonal a + of fun _ j => c j) = diagonal a * covDmx X * diagonal a := by
    rw [covDmx_affine, diagonal_transpose]
  refine ⟨?_, hY, ?_⟩
  · rw [standardizedDmx, ← centredDmx_mul, covDmx_centredDmx, covDmx_mul, diagonal_transpose]
    ext j k
    simp only [diagonal_mul, mul_diagonal, correlationDmx, of_apply, sdDmx]
    ring
  · rw [hY]
    ext j k
    simp only [correlationDmx, of_apply, diagonal_mul, mul_diagonal]
    have hs : ∀ l, √(a l * covDmx X l l * a l) = a l * √(covDmx X l l) := fun l => by
      rw [show a l * covDmx X l l * a l = (a l * a l) * covDmx X l l by ring,
        Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (ha l).le]
    rw [hs, hs, show a j * covDmx X j k * a k = (a j * a k) * covDmx X j k by ring,
      show a j * √(covDmx X j j) * (a k * √(covDmx X k k)) =
        (a j * a k) * (√(covDmx X j j) * √(covDmx X k k)) by ring,
      mul_div_mul_left _ _ (mul_pos (ha j) (ha k)).ne']

/-! ### Distances -/

/-- Let `S ∈ ℝ^{p × p}` be symmetric and positive definite. The Mahalanobis distance of
`x, y ∈ ℝ^p` for `S` is `d_M(x, y) = √((x - y)ᵀ S⁻¹ (x - y))`. When `S` is the sample covariance
matrix of `X`, we call `d_M` the Mahalanobis distance of the data.

In Lean: `S` is any square matrix, and the theorems assume that it is positive definite. -/
@[book "def:dmx-mahalanobis"]
noncomputable def mahalanobisDmx {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (x y : Fin p → ℝ) : ℝ :=
  √((x - y) ⬝ᵥ (S⁻¹ *ᵥ (x - y)))

theorem mulVec_dotProduct_dmx {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (v w : Fin p → ℝ) :
    (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Aᵀ *ᵥ w) := by
  rw [dotProduct_mulVec, vecMul_transpose]

/-- Let `X ∈ ℝ^{n × p}` have a positive definite sample covariance matrix `S_X`. Let
`A ∈ ℝ^{p × p}` be invertible, let `b ∈ ℝ^p`, and let `Y` have the rows `y_i = A x_i + b`. Then
`S_Y = A S_X Aᵀ` is positive definite, and for all `x, x' ∈ ℝ^p`,
`d_{M,Y}(A x + b, A x' + b) = d_{M,X}(x, x')`. -/
@[book "thm:dmx-mahalanobis-invariance"]
theorem mahalanobis_invariance_dmx {n p : ℕ} (X Y : Matrix (Fin n) (Fin p) ℝ)
    (hX : (covDmx X).PosDef) (A : Matrix (Fin p) (Fin p) ℝ) (hA : IsUnit A.det) (b : Fin p → ℝ)
    (hY : ∀ i, Y i = A *ᵥ X i + b) :
    covDmx Y = A * covDmx X * Aᵀ ∧ (covDmx Y).PosDef ∧
      ∀ x x', mahalanobisDmx (covDmx Y) (A *ᵥ x + b) (A *ᵥ x' + b) =
        mahalanobisDmx (covDmx X) x x' := by
  have hY' : Y = X * Aᵀ + of fun _ j => b j := by
    ext i j
    rw [hY]
    simp [mulVec, dotProduct, Matrix.mul_apply, mul_comm]
  have hS : covDmx Y = A * covDmx X * Aᵀ := by
    rw [hY', covDmx_affine, transpose_transpose]
  refine ⟨hS, ?_, fun x x' => ?_⟩
  · rw [hS]
    have := hX.mul_mul_conjTranspose_same (B := A)
      (vecMul_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 hA))
    simpa using this
  · have hAT : IsUnit Aᵀ.det := by rwa [det_transpose]
    have key : Aᵀ * (covDmx Y)⁻¹ * A = (covDmx X)⁻¹ := by
      rw [hS, Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_nonsing_inv_cancel_left _ _ hAT,
        nonsing_inv_mul_cancel_right _ _ hA]
    unfold mahalanobisDmx
    rw [show A *ᵥ x + b - (A *ᵥ x' + b) = A *ᵥ (x - x') by rw [mulVec_sub]; abel,
      mulVec_dotProduct_dmx, mulVec_mulVec, mulVec_mulVec, key]

/-- Let `X` have mean `x̄` and a positive definite sample covariance matrix `S = L Lᵀ`, with `L`
lower triangular. Let `w_i = L⁻¹(x_i - x̄)`, and let `W` have rows `w_iᵀ`. Then `W` has mean 0
and sample covariance `I`, and `d_M(x_i, x_j) = ‖w_i - w_j‖₂` for all `i, j`. For each orthogonal
`Q`, the rows `Q w_i` have the same two properties.

In Lean: the rows are `w_i = Q L⁻¹ (x_i - x̄)` for an orthogonal `Q`, and `Q = 1` gives the first
claims. The factor `L` need not be lower triangular. -/
@[book "prop:dmx-whitening"]
theorem whitening_dmx {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (hS : (covDmx X).PosDef)
    (L : Matrix (Fin p) (Fin p) ℝ) (hL : covDmx X = L * Lᵀ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (hQ : Q ∈ orthogonalGroup (Fin p) ℝ) (W : Matrix (Fin n) (Fin p) ℝ)
    (hW : ∀ i, W i = Q *ᵥ (L⁻¹ *ᵥ (X i - meanDmx X))) :
    meanDmx W = 0 ∧ covDmx W = 1 ∧
      ∀ i j, mahalanobisDmx (covDmx X) (X i) (X j) = √((W i - W j) ⬝ᵥ (W i - W j)) := by
  have hLu : IsUnit L.det := by
    have h := hS.det_pos
    rw [hL, det_mul, det_transpose] at h
    exact isUnit_iff_ne_zero.2 fun h0 => by simp [h0] at h
  have hQ1 : Q * Qᵀ = 1 := by
    simpa [star_eq_conjTranspose] using (mem_orthogonalGroup_iff (Fin p) ℝ).1 hQ
  have hQ2 : Qᵀ * Q = 1 := by
    simpa [star_eq_conjTranspose] using (mem_orthogonalGroup_iff' (Fin p) ℝ).1 hQ
  have hW' : W = centredDmx (X * (Q * L⁻¹)ᵀ) := by
    rw [centredDmx_mul]
    refine funext fun i => ?_
    rw [hW, mulVec_mulVec, mul_apply_eq_vecMul, vecMul_transpose]
    rfl
  have hrow : ∀ i j, W i - W j = (Q * L⁻¹) *ᵥ (X i - X j) := fun i j => by
    rw [hW, hW, mulVec_mulVec, mulVec_mulVec, ← mulVec_sub]
    congr 1
    abel
  refine ⟨by rw [hW', meanDmx_centredDmx], ?_, fun i j => ?_⟩
  · have hLL : L⁻¹ * L = 1 := nonsing_inv_mul L hLu
    have hLT : Lᵀ * L⁻¹ᵀ = 1 := by rw [← transpose_mul, hLL, transpose_one]
    rw [hW', covDmx_centredDmx, covDmx_mul, transpose_transpose, hL, transpose_mul]
    calc Q * L⁻¹ * (L * Lᵀ) * (L⁻¹ᵀ * Qᵀ) = Q * (L⁻¹ * L) * (Lᵀ * L⁻¹ᵀ) * Qᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hLL, hLT, Matrix.mul_one, Matrix.mul_one, hQ1]
  · unfold mahalanobisDmx
    rw [hrow, mulVec_dotProduct_dmx, mulVec_mulVec, hL, Matrix.mul_inv_rev, transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ2, Matrix.one_mul, transpose_nonsing_inv]

/-! ### The Gram matrix -/

/-- Let `X ∈ ℝ^{n × p}` have rows `x_1ᵀ, …, x_nᵀ`. The Gram matrix of the rows is
`G = X Xᵀ ∈ ℝ^{n × n}`, with `g_{ij} = x_iᵀ x_j`. The matrix of squared distances is
`D ∈ ℝ^{n × n}` with `d_{ij} = ‖x_i - x_j‖₂²`. More generally, a symmetric matrix with nonnegative
entries and zero diagonal is a dissimilarity matrix.

In Lean: the Gram matrix. It is Mathlib's `Matrix.gram` of the rows, by `gramDmx_eq_gram`. -/
@[book "def:dmx-gram"]
def gramDmx {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  X * Xᵀ

/-- The matrix of squared distances `d_{ij} = ‖x_i - x_j‖₂²` of the rows of `X`. -/
@[book "def:dmx-gram"]
def sqDistDmx {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => (X i - X j) ⬝ᵥ (X i - X j)

/-- A dissimilarity matrix is a symmetric matrix with nonnegative entries and zero diagonal. -/
@[book "def:dmx-gram"]
def IsDissimilarityDmx {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Dᵀ = D ∧ (∀ i j, 0 ≤ D i j) ∧ ∀ i, D i i = 0

/-- The Gram matrix of the rows is `Matrix.gram` of the rows, seen in `EuclideanSpace ℝ (Fin p)`. -/
theorem gramDmx_eq_gram {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    gramDmx X = Matrix.gram ℝ fun i => WithLp.toLp 2 (X i) := by
  ext i j
  simp [gramDmx, Matrix.gram, Matrix.mul_apply, PiLp.inner_apply, mul_comm]

/-- The Gram matrix is positive semidefinite, by `Matrix.posSemidef_gram`. -/
theorem gramDmx_posSemidef {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : (gramDmx X).PosSemidef := by
  rw [gramDmx_eq_gram]
  exact Matrix.posSemidef_gram ℝ _

/-- The matrix of squared distances is a dissimilarity matrix. -/
theorem sqDistDmx_isDissimilarity {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    IsDissimilarityDmx (sqDistDmx X) := by
  refine ⟨?_, fun i j => ?_, fun i => ?_⟩
  · ext i j
    simp only [dotProduct, transpose_apply, sqDistDmx, of_apply, Pi.sub_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp only [sqDistDmx, of_apply, dotProduct]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  · simp [sqDistDmx]

/-- Let `G = X Xᵀ`, let `g ∈ ℝ^n` be the diagonal of `G`, and let `D` be the matrix of squared
distances of the rows of `X`. Then `D = g 1ᵀ + 1 gᵀ - 2 G`. -/
@[book "thm:dmx-gram-distance"]
theorem gram_distance_dmx {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    sqDistDmx X = vecMulVec (gramDmx X).diag (fun _ => 1) +
      vecMulVec (fun _ => 1) (gramDmx X).diag - (2 : ℝ) • gramDmx X := by
  ext i j
  simp only [sqDistDmx, gramDmx, of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    vecMulVec_apply, diag_apply, Matrix.mul_apply, transpose_apply, dotProduct, Pi.sub_apply,
    smul_eq_mul, mul_one, one_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### Missing values -/

/-- The mean of a column `v ∈ ℝ^N`. -/
noncomputable def vecMeanDmx {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  (∑ i, v i) / N

/-- The sample variance of a column `v ∈ ℝ^N`, with the divisor `N - 1`. -/
noncomputable def vecVarDmx {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  (∑ i, (v i - vecMeanDmx v) ^ 2) / (N - 1)

/-- Let `x_1, …, x_m` be the observed values of a column, with mean `x̄_m` and sample variance
`s_m²`, and let the other `n - m` entries be missing, with `2 ≤ m < n`. Fill each missing entry
with `x̄_m`. The filled column has mean `x̄_m` and sample variance
`s_n² = (m - 1)/(n - 1) s_m² < s_m²`.

In Lean: `n = m + k` with `k ≥ 1`, and the filled column is `Fin.append x (fun _ => x̄_m)`. The
strict inequality needs `s_m² > 0`, that is, observed values that are not all equal. -/
@[book "prop:dmx-mean-imputation"]
theorem mean_imputation_dmx {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (x : Fin m → ℝ) :
    vecMeanDmx (Fin.append x fun _ : Fin k => vecMeanDmx x) = vecMeanDmx x ∧
      vecVarDmx (Fin.append x fun _ : Fin k => vecMeanDmx x) =
        ((m : ℝ) - 1) / ((m : ℝ) + k - 1) * vecVarDmx x ∧
      (0 < vecVarDmx x → vecVarDmx (Fin.append x fun _ : Fin k => vecMeanDmx x) < vecVarDmx x) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm0 : (m : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < m).ne'
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hmk : (m : ℝ) + k - 1 ≠ 0 := by linarith
  have hsum : ∑ i, x i = m * vecMeanDmx x := by
    rw [vecMeanDmx, mul_div_cancel₀ _ hm0]
  have hmean : vecMeanDmx (Fin.append x fun _ : Fin k => vecMeanDmx x) = vecMeanDmx x := by
    change (∑ i, Fin.append x (fun _ : Fin k => vecMeanDmx x) i) / ((m + k : ℕ) : ℝ) =
      vecMeanDmx x
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [hsum, Nat.cast_add, div_eq_iff (by linarith : (0 : ℝ) < m + k).ne']
    ring
  have hvar : vecVarDmx (Fin.append x fun _ : Fin k => vecMeanDmx x) =
      ((m : ℝ) - 1) / ((m : ℝ) + k - 1) * vecVarDmx x := by
    rw [vecVarDmx, vecVarDmx, hmean, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
    push_cast
    field_simp
  refine ⟨hmean, hvar, fun hpos => ?_⟩
  rw [hvar]
  exact mul_lt_of_lt_one_left hpos ((div_lt_one (by linarith)).2 (by linarith))

/-! ### The curse of dimensionality -/

/-- The volume `V_d = π^{d/2} / Γ(d/2 + 1)` of the unit ball in `ℝ^d`. -/
noncomputable def ballVolDmx (d : ℕ) : ℝ :=
  π ^ ((d : ℝ) / 2) / Real.Gamma (d / 2 + 1)

theorem ballVolDmx_nonneg (d : ℕ) : 0 ≤ ballVolDmx d :=
  div_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos (by positivity)).le

theorem ballVolDmx_tendsto : Tendsto ballVolDmx atTop (𝓝 0) := by
  have hk : Tendsto (fun d : ℕ => d / 2) atTop atTop := Nat.tendsto_div_const_atTop two_ne_zero
  have h1 : Tendsto (fun d : ℕ => π * (π ^ (d / 2) / ((d / 2).factorial : ℝ))) atTop (𝓝 0) := by
    simpa using ((FloorSemiring.tendsto_pow_div_factorial_atTop π).comp hk).const_mul π
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall ballVolDmx_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hk1 : 1 ≤ d / 2 := by omega
  have hkd : ((d / 2 : ℕ) : ℝ) ≤ d / 2 := by
    rw [le_div_iff₀ two_pos]
    exact_mod_cast (by omega : d / 2 * 2 ≤ d)
  have hdk : (d : ℝ) / 2 ≤ ((d / 2 : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ two_pos]
    exact_mod_cast (by omega : d ≤ (d / 2 + 1) * 2)
  have hk1' : (1 : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by exact_mod_cast hk1
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hG : ((d / 2).factorial : ℝ) ≤ Real.Gamma (d / 2 + 1) := by
    rw [← Real.Gamma_nat_eq_factorial]
    exact Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 (by linarith))
      (Set.mem_Ici.2 (by linarith)) (by linarith)
  have hP : π ^ ((d : ℝ) / 2) ≤ π * π ^ (d / 2) := by
    rw [← pow_succ', ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by push_cast; linarith)
  rw [ballVolDmx, mul_div_assoc']
  exact div_le_div₀ (by positivity) hP (by positivity) hG

/-- The volume of the unit ball in `ℝ^d` is `V_d = π^{d/2} / Γ(d/2 + 1)`, with the gamma
function `Γ`. The fraction `V_d / 2^d` of the cube `[-1, 1]^d` inside the ball decreases to 0 as
`d → ∞`, and `V_d → 0` as well.

In Lean: the volume formula for `d ≥ 1`, and the limits `V_d → 0` and `V_d / 2^d → 0`.

Partial: That the fraction `V_d / 2^d` decreases at each step is left out. -/
@[book "prop:dmx-ball-volume"]
theorem ball_volume_dmx :
    (∀ d : ℕ, 0 < d → MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      ENNReal.ofReal (ballVolDmx d)) ∧
      Tendsto ballVolDmx atTop (𝓝 0) ∧ Tendsto (fun d : ℕ => ballVolDmx d / 2 ^ d) atTop (𝓝 0) := by
  refine ⟨fun d hd => ?_, ballVolDmx_tendsto, ?_⟩
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
      ballVolDmx, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 3
    ring
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ballVolDmx_tendsto
      (Eventually.of_forall fun d => div_nonneg (ballVolDmx_nonneg d) (by positivity))
      (Eventually.of_forall fun d => div_le_self (ballVolDmx_nonneg d) (one_le_pow₀ one_le_two))

end Math3.C5
