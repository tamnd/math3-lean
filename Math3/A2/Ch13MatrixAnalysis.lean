/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Math3.Core

/-!
# A2 Chapter 13: matrix analysis

This module states and proves the results of Chapter 13 of the volume A2.

* Norms, the operator norm and its rules, and the formula for the operator norm of the norm
  `‖·‖_∞`.
* The spectral radius, the bound `ρ(A) ≤ ‖A‖`, Gelfand's formula and the Neumann series.
* The matrices near an invertible matrix.
* The Gershgorin discs, the Gershgorin theorem and the diagonally dominant matrices.
* Irreducible and primitive matrices.

The formulas for `‖A‖_1` and `‖A‖_2`, the norm near the spectral radius, the test `A^k → 0`,
the perturbation of a linear system, the backward error, the second part of the Gershgorin
theorem, the theorem of Bauer and Fike, the min-max theorems, the theorem of Perron and Frobenius
and the rate of a Markov chain are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A2

open scoped NNReal ENNReal Topology
open Filter

/-! ### Norms -/

/-- A norm on a vector space `V` over `F` is a function `x ↦ ‖x‖` from `V` to `[0, ∞)` such that
for all `x`, `y` in `V` and `c` in `F`:

1. `‖x‖ = 0` only for `x = 0`;
2. `‖cx‖ = |c| ‖x‖`;
3. `‖x + y‖ ≤ ‖x‖ + ‖y‖`.

In Lean: the field `F` is a normed field, and `|c|` is its norm `‖c‖`. By `manNormOfNormed`, the
norm of a normed space of Mathlib is a norm. -/
@[book "def:man-norm"]
structure ManNorm (F V : Type*) [NormedField F] [AddCommGroup V] [Module F V] where
  /-- The norm `‖x‖`. -/
  norm : V → ℝ
  /-- The norm takes values in `[0, ∞)`. -/
  nonneg : ∀ x, 0 ≤ norm x
  /-- Only `0` has the norm `0`. -/
  eq_zero : ∀ x, norm x = 0 → x = 0
  /-- `‖cx‖ = |c| ‖x‖`. -/
  smul : ∀ (c : F) (x : V), norm (c • x) = ‖c‖ * norm x
  /-- The triangle inequality. -/
  add_le : ∀ x y, norm (x + y) ≤ norm x + norm y

/-- The norm of a normed space of Mathlib is a norm. -/
def manNormOfNormed (F V : Type*) [NormedField F] [NormedAddCommGroup V] [NormedSpace F V] :
    ManNorm F V where
  norm x := ‖x‖
  nonneg := norm_nonneg
  eq_zero _ h := norm_eq_zero.1 h
  smul := norm_smul
  add_le := norm_add_le

/-- Let `‖·‖` be a norm on `F^n`. The operator norm of an `n × n` matrix `A` is
`‖A‖ = max_{x ≠ 0} ‖Ax‖ / ‖x‖ = max_{‖x‖ = 1} ‖Ax‖`. We write `‖A‖_1`, `‖A‖_2` and `‖A‖_∞` for
the operator norms of the three norms `‖·‖_1`, `‖·‖_2` and `‖·‖_∞`.

In Lean: the space `F^n` with its norm is a normed space `E`, the matrix is a continuous linear
map `A : E →L[𝕜] E`, and `manOpNorm A` is the operator norm `‖A‖` of Mathlib. By
`manOpNorm_le_iff`, `‖A‖` is the least `M ≥ 0` with `‖Ax‖ ≤ M ‖x‖` for all `x`. -/
@[book "def:man-operator-norm"]
noncomputable abbrev manOpNorm {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (A : E →L[𝕜] E) : ℝ :=
  ‖A‖

/-- The operator norm is at most `M ≥ 0` exactly when `‖Ax‖ ≤ M ‖x‖` for all `x`. -/
theorem manOpNorm_le_iff {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (A : E →L[𝕜] E) {M : ℝ} (hM : 0 ≤ M) :
    manOpNorm A ≤ M ↔ ∀ x, ‖A x‖ ≤ M * ‖x‖ :=
  A.opNorm_le_iff hM

/-- An operator norm is a norm on the `n × n` matrices, and for all `A`, `B` and `x`,
`‖Ax‖ ≤ ‖A‖ ‖x‖`, `‖AB‖ ≤ ‖A‖ ‖B‖` and `‖I‖ = 1`.

In Lean: the space `E` is not `0`, and the first three parts say that the operator norm is a
norm. -/
@[book "prop:man-operator-norm-rules"]
theorem man_operator_norm_rules {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] :
    (∀ A : E →L[𝕜] E, ‖A‖ = 0 ↔ A = 0) ∧
      (∀ (c : 𝕜) (A : E →L[𝕜] E), ‖c • A‖ = ‖c‖ * ‖A‖) ∧
      (∀ A B : E →L[𝕜] E, ‖A + B‖ ≤ ‖A‖ + ‖B‖) ∧
      (∀ (A : E →L[𝕜] E) (x : E), ‖A x‖ ≤ ‖A‖ * ‖x‖) ∧
      (∀ A B : E →L[𝕜] E, ‖A.comp B‖ ≤ ‖A‖ * ‖B‖) ∧
      ‖ContinuousLinearMap.id 𝕜 E‖ = 1 :=
  ⟨fun _ => norm_eq_zero, fun c A => norm_smul c A, norm_add_le, fun A x => A.le_opNorm x,
    fun A B => A.opNorm_comp_le B, ContinuousLinearMap.norm_id⟩

section Linfty

attribute [local instance] Matrix.linftyOpSeminormedAddCommGroup

/-- For an `n × n` matrix `A`, `‖A‖_1 = max_j ∑_i |a_ij|`, `‖A‖_∞ = max_i ∑_j |a_ij|` and
`‖A‖_2 = σ_1(A)`. So `‖A‖_1` is the largest column sum of the `|a_ij|`, and `‖A‖_∞` is the
largest row sum.

In Lean: this is the formula for `‖A‖_∞`. The space `n → 𝕜` carries the norm `‖·‖_∞` of Mathlib,
the matrix acts on it by `Matrix.mulVecLin`, and the maximum is a `Finset.sup`. -/
@[book "prop:man-norm-formulas"]
theorem man_norm_formulas_linfty {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] (A : Matrix n n 𝕜) :
    ‖LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)‖ =
      ((Finset.univ.sup fun i => ∑ j, ‖A i j‖₊ : ℝ≥0) : ℝ) := by
  have h := Matrix.linfty_opNorm_eq_opNorm A
  rw [Matrix.linfty_opNorm_def] at h
  exact h.symm

end Linfty

/-! ### The spectral radius -/

/-- The spectral radius of a complex `n × n` matrix `A` is
`ρ(A) = max {|λ| : λ is an eigenvalue of A}`.

In Lean: the maximum is the supremum `sSup` of a finite set of real numbers. It is `0` for
`n = 0`, when `A` has no eigenvalue. By `le_manRho`, `|λ| ≤ ρ(A)` for each eigenvalue `λ`. -/
@[book "def:man-spectral-radius"]
noncomputable def manRho {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ :=
  sSup ((fun μ : ℂ => ‖μ‖) '' {μ | Module.End.HasEigenvalue (Matrix.toLin' A) μ})

/-- Each eigenvalue `λ` of `A` has `|λ| ≤ ρ(A)`. -/
theorem le_manRho {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) : ‖μ‖ ≤ manRho A :=
  le_csSup ((Module.End.finite_hasEigenvalue (f := Matrix.toLin' A)).image _).bddAbove
    ⟨μ, hμ, rfl⟩

/-- Let `‖·‖` be a norm on `ℂ^n`. For each `n × n` matrix `A`, `ρ(A) ≤ ‖A‖` in the operator norm.

In Lean: the matrix is a continuous linear map `T` of a complex normed space, and the statement
says that `|λ| ≤ ‖T‖` for each eigenvalue `λ` of `T`. -/
@[book "prop:man-rho-norm"]
theorem man_rho_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (T : E →ₗ[ℂ] E) μ) : ‖μ‖ ≤ ‖T‖ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h1 : T v = μ • v := by simpa using Module.End.mem_eigenspace_iff.1 hv.1
  have h2 : 0 < ‖v‖ := norm_pos_iff.2 hv.2
  have h3 : ‖μ‖ * ‖v‖ ≤ ‖T‖ * ‖v‖ := by
    rw [← norm_smul, ← h1]
    exact T.le_opNorm v
  exact le_of_mul_le_mul_right h3 h2

/-- Let `A` be a complex `n × n` matrix, and let `‖·‖` be a norm on the `n × n` matrices. Then
`ρ(A) = lim_{k → ∞} ‖A^k‖^{1/k}`. Moreover `A^k → 0` as `k → ∞` if and only if `ρ(A) < 1`.

In Lean: this is the first part. The matrix is a continuous linear map `T` of a
finite-dimensional complex normed space with the operator norm, and `spectralRadius ℂ T` is the
spectral radius of Mathlib, the supremum of the `|λ|` over the spectrum of `T`, with values in
`[0, ∞]`. In finite dimension the spectrum is the set of the eigenvalues. -/
@[book "thm:man-gelfand"]
theorem man_gelfand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →L[ℂ] E) :
    Tendsto (fun k : ℕ => ENNReal.ofReal (‖T ^ k‖ ^ (1 / k : ℝ))) atTop
      (𝓝 (spectralRadius ℂ T)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  exact spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T

/-- Let `ρ(A) < 1`. Then `I - A` is invertible, and `(I - A)⁻¹ = ∑_{k ≥ 0} A^k`, where the series
converges entry by entry. If `‖A‖ < 1` in an operator norm, then
`‖(I - A)⁻¹‖ ≤ 1 / (1 - ‖A‖)`.

In Lean: the hypothesis is `‖A‖ < 1` in place of `ρ(A) < 1`. The matrix lies in a complete
normed ring `R` with `‖1‖ = 1`, such as the continuous linear maps of a finite-dimensional normed
space with the operator norm, and `Ring.inverse` is the inverse of a unit. -/
@[book "prop:man-neumann"]
theorem man_neumann {R : Type*} [NormedRing R] [NormOneClass R] [CompleteSpace R] (A : R)
    (hA : ‖A‖ < 1) :
    IsUnit (1 - A) ∧ HasSum (fun k => A ^ k) (Ring.inverse (1 - A)) ∧
      ‖Ring.inverse (1 - A)‖ ≤ 1 / (1 - ‖A‖) := by
  refine ⟨isUnit_one_sub_of_norm_lt_one hA, hasSum_geom_series_inverse A hA, ?_⟩
  rw [← geom_series_eq_inverse A hA]
  have := tsum_geometric_le_of_norm_lt_one A hA
  rwa [norm_one, sub_self, zero_add, ← one_div] at this

/-! ### Perturbation -/

/-- Let `A` be invertible and `‖A⁻¹‖ ‖E‖ < 1` in an operator norm. Then `A + E` is invertible,
and `‖(A + E)⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖A⁻¹‖ ‖E‖)`.

In Lean: the matrices lie in a complete normed ring `R` with `‖1‖ = 1`, `A` is a unit `a` of `R`,
and the unit `u` is `A + E`. -/
@[book "lem:man-near-invertible"]
theorem man_near_invertible {R : Type*} [NormedRing R] [NormOneClass R] [CompleteSpace R]
    (a : Rˣ) (e : R) (h : ‖(↑a⁻¹ : R)‖ * ‖e‖ < 1) :
    ∃ u : Rˣ, (u : R) = a + e ∧
      ‖(↑u⁻¹ : R)‖ ≤ ‖(↑a⁻¹ : R)‖ / (1 - ‖(↑a⁻¹ : R)‖ * ‖e‖) := by
  set t : R := -(↑a⁻¹ * e) with ht
  have htn : ‖t‖ ≤ ‖(↑a⁻¹ : R)‖ * ‖e‖ := by
    rw [ht, norm_neg]
    exact norm_mul_le _ _
  have ht1 : ‖t‖ < 1 := htn.trans_lt h
  refine ⟨a * Units.oneSub t ht1, ?_, ?_⟩
  · simp only [Units.val_mul, Units.val_oneSub, ht, sub_neg_eq_add, mul_add, mul_one,
      Units.mul_inv_cancel_left]
  · have hs : ‖∑' n : ℕ, t ^ n‖ ≤ 1 / (1 - ‖t‖) := by
      have := tsum_geometric_le_of_norm_lt_one t ht1
      rwa [norm_one, sub_self, zero_add, ← one_div] at this
    have hinv : (↑(a * Units.oneSub t ht1)⁻¹ : R) = (∑' n : ℕ, t ^ n) * ↑a⁻¹ := by
      rw [mul_inv_rev, Units.val_mul]
      rfl
    rw [hinv]
    calc ‖(∑' n : ℕ, t ^ n) * ↑a⁻¹‖ ≤ ‖∑' n : ℕ, t ^ n‖ * ‖(↑a⁻¹ : R)‖ := norm_mul_le _ _
      _ ≤ 1 / (1 - ‖t‖) * ‖(↑a⁻¹ : R)‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ ≤ 1 / (1 - ‖(↑a⁻¹ : R)‖ * ‖e‖) * ‖(↑a⁻¹ : R)‖ :=
          mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le (by linarith) (by linarith)) (norm_nonneg _)
      _ = ‖(↑a⁻¹ : R)‖ / (1 - ‖(↑a⁻¹ : R)‖ * ‖e‖) := by ring

/-! ### The Gershgorin discs -/

/-- Let `A` be an `n × n` complex matrix and `R_i = ∑_{j ≠ i} |a_ij|`. The Gershgorin disc number
`i` of `A` is the closed disc `D_i = {z ∈ ℂ : |z - a_ii| ≤ R_i}`.

In Lean: the sum over `j ≠ i` runs over `Finset.univ.erase i`. By `manDisc_eq_closedBall`, the
disc is a closed ball of Mathlib. -/
@[book "def:man-gershgorin-disc"]
def manDisc {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (i : n) : Set ℂ :=
  {z | ‖z - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖}

/-- The Gershgorin disc is the closed ball about `a_ii` of radius `R_i`. -/
theorem manDisc_eq_closedBall {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (i : n) : manDisc A i = Metric.closedBall (A i i) (∑ j ∈ Finset.univ.erase i, ‖A i j‖) := by
  ext z
  simp [manDisc, dist_eq_norm]

/-- Let `A` be an `n × n` complex matrix.

1. Every eigenvalue of `A` lies in the union `D_1 ∪ ⋯ ∪ D_n`.
2. If the union of `k` of the discs meets none of the other `n - k` discs, then it holds exactly
   `k` eigenvalues of `A`, counted with algebraic multiplicity.

In Lean: this is the first part. -/
@[book "thm:man-gershgorin"]
theorem man_gershgorin {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) : ∃ i, μ ∈ manDisc A i := by
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hμ
  exact ⟨i, by rw [manDisc_eq_closedBall]; exact hi⟩

/-- If `|a_ii| > R_i` for every `i`, then `A` is invertible. -/
@[book "cor:man-diagonally-dominant"]
theorem man_diagonally_dominant {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ < ‖A i i‖) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 (det_ne_zero_of_sum_row_lt_diag h))

/-! ### Irreducible and primitive matrices -/

/-- We call a square matrix `A ≥ 0` an irreducible matrix if for all `i` and `j`, also for
`i = j`, its graph has a path of length at least 1 from `j` to `i`.

In Lean: the graph has an edge `j → i` when `a_ij > 0`, and a path of length at least 1 is a
chain of edges, `Relation.TransGen`. By `manIrreducible_of_pos`, a matrix `A > 0` is
irreducible. -/
@[book "def:man-irreducible"]
def ManIrreducible {n : Type*} (A : Matrix n n ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i j, Relation.TransGen (fun a b => 0 < A b a) j i

/-- A matrix with positive entries is irreducible. -/
theorem manIrreducible_of_pos {n : Type*} (A : Matrix n n ℝ) (h : ∀ i j, 0 < A i j) :
    ManIrreducible A :=
  ⟨fun i j => (h i j).le, fun i j => Relation.TransGen.single (h i j)⟩

/-- We call a square matrix `A ≥ 0` a primitive matrix if `A^m > 0` for some `m ≥ 1`.

In Lean: `A^m > 0` says that each entry of `A^m` is positive. By `manPrimitive_of_pos`, a matrix
`A > 0` is primitive. -/
@[book "def:man-primitive"]
def ManPrimitive {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∃ m ≥ 1, ∀ i j, 0 < (A ^ m) i j

/-- A matrix with positive entries is primitive. -/
theorem manPrimitive_of_pos {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (h : ∀ i j, 0 < A i j) : ManPrimitive A :=
  ⟨fun i j => (h i j).le, 1, le_rfl, by simpa using h⟩

end Math3.A2
