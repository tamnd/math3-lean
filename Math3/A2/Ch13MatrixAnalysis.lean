/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Topology.Order.Compact
import Math3.A1.Ch09MarkovGraphsOdes
import Math3.Core

/-!
# A2 Chapter 13: matrix analysis

This module states and proves the results of Chapter 13 of the volume A2.

* Norms, the operator norm and its rules, and the formula for the operator norm of the norm
  `‖·‖_∞`.
* The spectral radius, the bound `ρ(A) ≤ ‖A‖`, Gelfand's formula and the Neumann series.
* The matrices near an invertible matrix.
* The Gershgorin discs, the Gershgorin theorem and the diagonally dominant matrices.
* Irreducible and primitive matrices, the theorem of Perron and Frobenius and the bounds of
  Collatz and Wielandt.

The formulas for `‖A‖_1` and `‖A‖_2`, the norm near the spectral radius, the test `A^k → 0`,
the perturbation of a linear system, the backward error, the second part of the Gershgorin
theorem, the theorem of Bauer and Fike, the min-max theorems, the positive power `(I + A)^(n - 1)`
of an irreducible matrix and the rate of a Markov chain are not stated here.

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
`[0, ∞]`. In finite dimension the spectrum is the set of the eigenvalues.

Partial: The case of another norm on the matrices, and the second part, that `A^k → 0` exactly when
`ρ(A) < 1`, are left out. -/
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

In Lean: this is the first part.

Partial: The second part, on the number of eigenvalues in a union of discs that meets no other disc,
is left out. -/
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

/-! ### The theorem of Perron and Frobenius -/

section PerronFrobenius

open Matrix

variable {n : ℕ}

/-- The powers of a matrix `A ≥ 0` are `≥ 0`. -/
theorem man_pow_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) :
    ∀ i j, 0 ≤ (A ^ k) i j := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)

/-- If `M ≥ 0`, `w ≥ 0`, `m_ij > 0` and `w_j > 0`, then `(Mw)_i > 0`. -/
theorem man_mulVec_apply_pos {M : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hw : ∀ j, 0 ≤ w j) {i j : Fin n} (hij : 0 < M i j)
    (hj : 0 < w j) : 0 < (M *ᵥ w) i :=
  calc 0 < M i j * w j := mul_pos hij hj
    _ ≤ ∑ l, M i l * w l := Finset.single_le_sum (f := fun l => M i l * w l)
        (fun l _ => mul_nonneg (hM i l) (hw l)) (Finset.mem_univ j)
    _ = (M *ᵥ w) i := rfl

/-- If `B > 0`, `w ≥ 0` and `w ≠ 0`, then `Bw > 0`. -/
theorem man_mulVec_pos {B : Matrix (Fin n) (Fin n) ℝ} (hB : ∀ i j, 0 < B i j)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) (i : Fin n) : 0 < (B *ᵥ w) i := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
  exact man_mulVec_apply_pos (fun i j => (hB i j).le) hw (hB i j)
    (lt_of_le_of_ne (hw j) (Ne.symm hj))

/-- If `Mw = λw`, then `M^k w = λ^k w`. -/
theorem man_pow_mulVec {R : Type*} [CommRing R] {M : Matrix (Fin n) (Fin n) R}
    {w : Fin n → R} {μ : R} (h : M *ᵥ w = μ • w) (k : ℕ) : (M ^ k) *ᵥ w = μ ^ k • w := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul]
  | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ]

/-- The powers of a real matrix, seen as a complex matrix. -/
theorem man_map_ofReal_pow (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    A.map Complex.ofReal ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    ext i j
    rw [map_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

/-- For `A ≥ 0`, `|(Aw)_i| ≤ (A|w|)_i`. -/
theorem man_abs_mulVec_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (w : Fin n → ℝ) (i : Fin n) : |(A *ᵥ w) i| ≤ (A *ᵥ fun j => |w j|) i := by
  change |∑ j, A i j * w j| ≤ ∑ j, A i j * |w j|
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [abs_mul, abs_of_nonneg (hA i j)]

/-- For `A ≥ 0` and a complex vector `w`, `|(Aw)_i| ≤ (A|w|)_i`. -/
theorem man_norm_mulVec_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (w : Fin n → ℂ) (i : Fin n) :
    ‖(A.map Complex.ofReal *ᵥ w) i‖ ≤ (A *ᵥ fun j => ‖w j‖) i := by
  change ‖∑ j, (A i j : ℂ) * w j‖ ≤ ∑ j, A i j * ‖w j‖
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA i j)]

/-- For an irreducible `A`, each entry `(i, j)` is positive in some power `A^k` with
`k ≥ 1`. -/
theorem ManIrreducible.exists_pow_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : ManIrreducible A)
    (i j : Fin n) : ∃ k, 1 ≤ k ∧ 0 < (A ^ k) i j := by
  have h := hA.2 i j
  induction h with
  | single h => exact ⟨1, le_rfl, by rwa [pow_one]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨k, hk, hpos⟩ := ih
    refine ⟨k + 1, by omega, ?_⟩
    rw [pow_succ', Matrix.mul_apply]
    calc 0 < A c b * (A ^ k) b j := mul_pos hbc hpos
      _ ≤ ∑ l, A c l * (A ^ k) l j := Finset.single_le_sum (f := fun l => A c l * (A ^ k) l j)
          (fun l _ => mul_nonneg (hA.1 c l) (man_pow_nonneg hA.1 k l j)) (Finset.mem_univ b)

/-- An irreducible `A` has a matrix `B > 0` that commutes with `A` and maps each eigenvector of
`A` to a multiple of itself. -/
theorem ManIrreducible.exists_pos_comm {A : Matrix (Fin n) (Fin n) ℝ} (hA : ManIrreducible A) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 < B i j) ∧ A * B = B * A ∧
      ∀ (w : Fin n → ℝ) (μ : ℝ), A *ᵥ w = μ • w → ∃ c : ℝ, B *ᵥ w = c • w := by
  choose k hk1 hk using hA.exists_pow_pos
  refine ⟨∑ p : Fin n × Fin n, A ^ k p.1 p.2, fun i j => ?_, ?_, fun w μ hw => ?_⟩
  · rw [Matrix.sum_apply]
    calc 0 < (A ^ k i j) i j := hk i j
      _ ≤ ∑ p : Fin n × Fin n, (A ^ k p.1 p.2) i j :=
        Finset.single_le_sum (f := fun p : Fin n × Fin n => (A ^ k p.1 p.2) i j)
          (fun p _ => man_pow_nonneg hA.1 _ i j) (Finset.mem_univ (i, j))
  · rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => (Commute.self_pow A _).eq
  · refine ⟨∑ p : Fin n × Fin n, μ ^ k p.1 p.2, ?_⟩
    rw [Matrix.sum_mulVec, Finset.sum_smul]
    exact Finset.sum_congr rfl fun p _ => man_pow_mulVec hw _

/-- The transpose of an irreducible matrix is irreducible. -/
theorem ManIrreducible.transpose {A : Matrix (Fin n) (Fin n) ℝ} (hA : ManIrreducible A) :
    ManIrreducible Aᵀ :=
  ⟨fun i j => hA.1 j i, fun i j =>
    (Relation.transGen_swap (r := fun a b => 0 < A b a)).mpr (hA.2 j i)⟩

/-- For `A ≥ 0`, the numbers `t` with `Ax ≥ tx` for some `x ≥ 0`, `x ≠ 0` have a largest
element `s ≥ 0`. -/
theorem man_exists_max_ratio [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    ∃ (s : ℝ) (z : Fin n → ℝ), 0 ≤ s ∧ (∀ i, 0 ≤ z i) ∧ z ≠ 0 ∧ (∀ i, s * z i ≤ (A *ᵥ z) i) ∧
      ∀ (x : Fin n → ℝ) (t : ℝ), (∀ i, 0 ≤ x i) → x ≠ 0 → (∀ i, t * x i ≤ (A *ᵥ x) i) →
        t ≤ s := by
  set C := ∑ i, ∑ j, A i j with hC_def
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hA i j
  set K : Set ((Fin n → ℝ) × ℝ) := (Set.Icc 0 1 ×ˢ Set.Icc 0 C) ∩
    ({p | ∑ i, p.1 i = 1} ∩ ⋂ i, {p | p.2 * p.1 i ≤ ∑ j, A i j * p.1 j}) with hK_def
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_eq ?_ continuous_const).inter (isClosed_iInter fun i => isClosed_le ?_ ?_))
    · exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst
    · exact continuous_snd.mul ((continuous_apply i).comp continuous_fst)
    · exact continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp continuous_fst)
  have hsingle : ∀ i, 0 ≤ (Pi.single 0 1 : Fin n → ℝ) i := fun i => by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have hK0 : ((Pi.single 0 1 : Fin n → ℝ), (0 : ℝ)) ∈ K := by
    refine ⟨⟨⟨hsingle, fun i => ?_⟩, le_rfl, hC⟩, ?_, Set.mem_iInter.mpr fun i => ?_⟩
    · change (Pi.single 0 1 : Fin n → ℝ) i ≤ 1
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    · change ∑ i, (Pi.single 0 1 : Fin n → ℝ) i = 1
      rw [Finset.sum_pi_single' 0 1, ite_eq_left_iff.mpr fun h => absurd (Finset.mem_univ 0) h]
    · rw [Set.mem_ofPred_eq, zero_mul]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hsingle j)
  obtain ⟨_, ⟨⟨z, s⟩, ⟨⟨hz01, hs⟩, hz1, hzs⟩, rfl⟩, hmax⟩ :=
    (hK.image continuous_snd).exists_isGreatest ⟨_, Set.mem_image_of_mem Prod.snd hK0⟩
  refine ⟨s, z, hs.1, fun i => hz01.1 i, ?_, fun i => Set.mem_iInter.mp hzs i,
    fun x t hx hx0 hxt => ?_⟩
  · rintro rfl
    exact zero_ne_one (Finset.sum_const_zero.symm.trans hz1)
  rcases le_or_gt t 0 with ht | ht
  · exact ht.trans hs.1
  set σ := ∑ i, x i with hσ_def
  have hσ : 0 < σ := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
    exact lt_of_lt_of_le (lt_of_le_of_ne (hx j) (Ne.symm hj))
      (Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ j))
  set y := σ⁻¹ • x with hy_def
  have hy0 : ∀ i, 0 ≤ y i := fun i => mul_nonneg (inv_nonneg.mpr hσ.le) (hx i)
  have hy1 : ∑ i, y i = 1 := by
    simp only [hy_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hσ.ne'
  have hyle : ∀ j, y j ≤ 1 := fun j =>
    (Finset.single_le_sum (fun i _ => hy0 i) (Finset.mem_univ j)).trans hy1.le
  have hyt : ∀ i, t * y i ≤ ∑ j, A i j * y j := by
    intro i
    have h := mul_le_mul_of_nonneg_left (hxt i) (inv_nonneg.mpr hσ.le)
    change σ⁻¹ * (t * x i) ≤ σ⁻¹ * ∑ j, A i j * x j at h
    rw [Finset.mul_sum] at h
    simp only [hy_def, Pi.smul_apply, smul_eq_mul]
    calc t * (σ⁻¹ * x i) = σ⁻¹ * (t * x i) := by ring
      _ ≤ ∑ j, σ⁻¹ * (A i j * x j) := h
      _ = ∑ j, A i j * (σ⁻¹ * x j) := Finset.sum_congr rfl fun j _ => by ring
  have htC : t ≤ C := by
    calc t = t * ∑ i, y i := by rw [hy1, mul_one]
      _ = ∑ i, t * y i := Finset.mul_sum _ _ _
      _ ≤ ∑ i, ∑ j, A i j * y j := Finset.sum_le_sum fun i _ => hyt i
      _ ≤ C := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_of_le_one_right (hA i j) (hyle j)
  exact hmax ⟨(y, t), ⟨⟨⟨hy0, hyle⟩, ht.le, htC⟩, hy1, Set.mem_iInter.mpr hyt⟩, rfl⟩

/-- The main step of the theorem of Perron and Frobenius. An irreducible `A` has a number
`s > 0` and a vector `z > 0` with `Az = sz`, such that `s` is the largest `t` with `Ax ≥ tx` for
some `x ≥ 0`, `x ≠ 0`, each `w ≥ 0`, `w ≠ 0` with `Aw ≥ sw` has `Aw = sw`, and each eigenvector
`w ≥ 0` of `A` is `> 0`. -/
theorem ManIrreducible.exists_perron [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ManIrreducible A) :
    ∃ (s : ℝ) (z : Fin n → ℝ), 0 < s ∧ (∀ i, 0 < z i) ∧ A *ᵥ z = s • z ∧
      (∀ (x : Fin n → ℝ) (t : ℝ), (∀ i, 0 ≤ x i) → x ≠ 0 → (∀ i, t * x i ≤ (A *ᵥ x) i) →
        t ≤ s) ∧
      (∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → w ≠ 0 → (∀ i, s * w i ≤ (A *ᵥ w) i) →
        A *ᵥ w = s • w) ∧
      ∀ (w : Fin n → ℝ) (μ : ℝ), (∀ i, 0 ≤ w i) → w ≠ 0 → A *ᵥ w = μ • w → ∀ i, 0 < w i := by
  obtain ⟨B, hB, hAB, hBw⟩ := hA.exists_pos_comm
  obtain ⟨s, z, hs0, hz, hz0, hzs, hmax⟩ := man_exists_max_ratio hA.1
  have hpos : ∀ (w : Fin n → ℝ) (μ : ℝ), (∀ i, 0 ≤ w i) → w ≠ 0 → A *ᵥ w = μ • w →
      ∀ i, 0 < w i := by
    intro w μ hw hw0 hAw i
    obtain ⟨c, hc⟩ := hBw w μ hAw
    have h := man_mulVec_pos hB hw hw0 i
    rw [hc, Pi.smul_apply, smul_eq_mul] at h
    refine lt_of_le_of_ne (hw i) fun h0 => ?_
    rw [← h0, mul_zero] at h
    exact lt_irrefl 0 h
  have heq : ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → w ≠ 0 → (∀ i, s * w i ≤ (A *ᵥ w) i) →
      A *ᵥ w = s • w := by
    intro w hw hw0 hws
    by_contra hne
    set d := A *ᵥ w - s • w with hd_def
    have hd : ∀ i, 0 ≤ d i := fun i => by
      rw [hd_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hws i]
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
    set v := B *ᵥ w with hv_def
    have hv : ∀ i, 0 < v i := man_mulVec_pos hB hw hw0
    have hBd : ∀ i, 0 < (B *ᵥ d) i := man_mulVec_pos hB hd hd0
    have hAv : A *ᵥ v = s • v + B *ᵥ d := by
      rw [hv_def, mulVec_mulVec, hAB, ← mulVec_mulVec, hd_def, mulVec_sub, mulVec_smul]
      abel
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => (B *ᵥ d) i / v i
    have hε : 0 < (B *ᵥ d) i₀ / v i₀ := div_pos (hBd i₀) (hv i₀)
    have hle := hmax v (s + (B *ᵥ d) i₀ / v i₀) (fun i => (hv i).le)
      (fun h0 => (hv i₀).ne' (by rw [h0, Pi.zero_apply])) fun i => by
        rw [hAv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul]
        have := (le_div_iff₀ (hv i)).mp (hi₀ i)
        linarith
    linarith
  have hAz := heq z hz hz0 hzs
  have hzpos := hpos z s hz hz0 hAz
  refine ⟨s, z, ?_, hzpos, hAz, hmax, heq, hpos⟩
  rcases hs0.lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨k, hk, hpk⟩ := hA.exists_pow_pos 0 0
  have h1 := man_pow_mulVec hAz k
  rw [← h, zero_pow (by omega), zero_smul] at h1
  have h2 := man_mulVec_apply_pos (man_pow_nonneg hA.1 k) hz hpk (hzpos 0)
  rw [h1, Pi.zero_apply] at h2
  exact lt_irrefl 0 h2

/-- An eigenvalue of a matrix has an eigenvector. -/
theorem man_exists_eigvec {A : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ w : Fin n → ℂ, w ≠ 0 ∧ A *ᵥ w = μ • w := by
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  obtain ⟨hw1, hw2⟩ := Module.End.hasEigenvector_iff.mp hw
  exact ⟨w, hw2, by rw [← Matrix.toLin'_apply]; exact Module.End.mem_eigenspace_iff.mp hw1⟩

/-- Let `A ≥ 0` and let `s` bound each `t` with `Ax ≥ tx` for some `x ≥ 0`, `x ≠ 0`. Each complex
eigenvalue `λ` of `A`, with the eigenvector `w`, has `A|w| ≥ |λ| |w|` and `|λ| ≤ s`. -/
theorem man_norm_le_of_eigvec {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j) {s : ℝ}
    (hmax : ∀ (x : Fin n → ℝ) (t : ℝ), (∀ i, 0 ≤ x i) → x ≠ 0 →
      (∀ i, t * x i ≤ (A *ᵥ x) i) → t ≤ s)
    {w : Fin n → ℂ} {μ : ℂ} (hw0 : w ≠ 0) (hw : A.map Complex.ofReal *ᵥ w = μ • w) :
    ‖μ‖ ≤ s ∧ ∀ i, ‖μ‖ * ‖w i‖ ≤ (A *ᵥ fun j => ‖w j‖) i := by
  have hge : ∀ i, ‖μ‖ * ‖w i‖ ≤ (A *ᵥ fun j => ‖w j‖) i := fun i => by
    have h := man_norm_mulVec_le hA w i
    rwa [hw, Pi.smul_apply, smul_eq_mul, norm_mul] at h
  exact ⟨hmax _ _ (fun j => norm_nonneg _)
    (fun h => hw0 (funext fun j => by simpa using congrFun h j)) hge, hge⟩

/-- The number `s` of `ManIrreducible.exists_perron` is the spectral radius. -/
theorem man_manRho_eq [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {s : ℝ} {z : Fin n → ℝ} (hs : 0 ≤ s) (hz : ∀ i, 0 < z i) (hAz : A *ᵥ z = s • z)
    (hmax : ∀ (x : Fin n → ℝ) (t : ℝ), (∀ i, 0 ≤ x i) → x ≠ 0 →
      (∀ i, t * x i ≤ (A *ᵥ x) i) → t ≤ s) :
    manRho (A.map Complex.ofReal) = s := by
  unfold manRho
  refine IsGreatest.csSup_eq ⟨⟨(s : ℂ), ?_, ?_⟩, ?_⟩
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun j => (z j : ℂ))
      (Module.End.hasEigenvector_iff.mpr ⟨?_, ?_⟩)
    · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      funext i
      change ∑ j, (A i j : ℂ) * (z j : ℂ) = (s : ℂ) * (z i : ℂ)
      have h := congrFun hAz i
      change ∑ j, A i j * z j = s * z i at h
      rw [← Complex.ofReal_mul, ← h, Complex.ofReal_sum]
      simp only [Complex.ofReal_mul]
    · intro h
      exact (hz 0).ne' (by simpa using congrFun h 0)
  · change ‖(s : ℂ)‖ = s
    rw [Complex.norm_real, Real.norm_of_nonneg hs]
  · rintro _ ⟨μ, hμ, rfl⟩
    obtain ⟨w, hw0, hw⟩ := man_exists_eigvec hμ
    exact (man_norm_le_of_eigvec hA hmax hw0 hw).1

/-- Let `A ≥ 0` be an irreducible `n × n` matrix and `r = ρ(A)`.

1. `r > 0`, and `r` is an eigenvalue of `A` with an eigenvector `x > 0`.
2. The eigenvalue `r` has algebraic multiplicity 1.
3. Every eigenvector `y ≥ 0` of `A` is a multiple of `x`.
4. If `A` is primitive, every eigenvalue `λ ≠ r` has `|λ| < r`.

In Lean: `n ≥ 1`, and `ρ(A)` is `manRho` of `A` seen as a complex matrix. The algebraic
multiplicity is `Math3.A1.algMult` of A1, and the eigenvalues of part 4 are the complex
eigenvalues. -/
@[book "thm:man-perron-frobenius"]
theorem man_perron_frobenius [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : ManIrreducible A) :
    (0 < manRho (A.map Complex.ofReal) ∧ ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧
      A *ᵥ x = manRho (A.map Complex.ofReal) • x ∧
      ∀ (y : Fin n → ℝ) (μ : ℝ), (∀ i, 0 ≤ y i) → y ≠ 0 → A *ᵥ y = μ • y →
        ∃ c : ℝ, y = c • x) ∧
    Math3.A1.algMult A (manRho (A.map Complex.ofReal)) = 1 ∧
    (ManPrimitive A → ∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ →
      μ ≠ manRho (A.map Complex.ofReal) → ‖μ‖ < manRho (A.map Complex.ofReal)) := by
  obtain ⟨s, z, hs, hz, hAz, hmax, heq, hpos⟩ := hA.exists_perron
  obtain ⟨s', u, -, hu, hAu, -, -, -⟩ := hA.transpose.exists_perron
  rw [man_manRho_eq hA.1 hs.le hz hAz hmax]
  have hzne : z ≠ 0 := fun h => (hz 0).ne' (by rw [h, Pi.zero_apply])
  -- the left eigenvector `u > 0`
  have hdot : ∀ y : Fin n → ℝ, u ⬝ᵥ (A *ᵥ y) = s' * (u ⬝ᵥ y) := fun y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hAu, smul_dotProduct, smul_eq_mul]
  have hupos : ∀ y : Fin n → ℝ, (∀ i, 0 ≤ y i) → y ≠ 0 → 0 < u ⬝ᵥ y := fun y hy hy0 => by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy0
    calc 0 < u j * y j := mul_pos (hu j) (lt_of_le_of_ne (hy j) (Ne.symm hj))
      _ ≤ ∑ l, u l * y l := Finset.single_le_sum (f := fun l => u l * y l)
          (fun l _ => mul_nonneg (hu l).le (hy l)) (Finset.mem_univ j)
      _ = u ⬝ᵥ y := rfl
  have huz := hupos z (fun i => (hz i).le) hzne
  have hss : s' = s := by
    have h := hdot z
    rw [hAz, dotProduct_smul, smul_eq_mul] at h
    exact (mul_right_cancel₀ huz.ne' h).symm
  -- the real eigenvectors for `s` are the multiples of `z`
  have hline : ∀ w : Fin n → ℝ, A *ᵥ w = s • w → ∃ c : ℝ, w = c • z := by
    intro w hw
    refine ⟨w 0 / z 0, ?_⟩
    set v := w - (w 0 / z 0) • z with hv_def
    have hv : A *ᵥ v = s • v := by
      rw [hv_def, mulVec_sub, mulVec_smul, hw, hAz, smul_sub, smul_comm]
    have hv0 : v 0 = 0 := by
      rw [hv_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hz 0).ne',
        sub_self]
    by_contra hne
    have hvne : v ≠ 0 := by
      rw [hv_def]
      exact sub_ne_zero.mpr hne
    have habs : ∀ i, s * |v i| ≤ (A *ᵥ fun j => |v j|) i := fun i => by
      have h := man_abs_mulVec_le hA.1 v i
      rwa [hv, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs] at h
    have hvn : (fun j => |v j|) ≠ 0 := fun h => hvne (funext fun j => by simpa using congrFun h j)
    have h0 := hpos _ s (fun j => abs_nonneg _) hvn (heq _ (fun j => abs_nonneg _) hvn habs) 0
    simp [hv0] at h0
  refine ⟨⟨hs, z, hz, hAz, fun y μ hy hy0 hAy => ?_⟩, ?_, ?_⟩
  · -- part 3
    have h := hdot y
    rw [hAy, dotProduct_smul, smul_eq_mul, hss] at h
    have hμ : μ = s := mul_right_cancel₀ (hupos y hy hy0).ne' h
    rw [hμ] at hAy
    exact hline y hAy
  · -- part 2
    refine (Math3.A1.algMult_eq_geomMult_of_ker_sq A s fun y hy => ?_).trans ?_
    · have h0 : u ⬝ᵥ ((A - s • 1) *ᵥ y) = 0 := by
        rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, hdot, hss, dotProduct_smul,
          smul_eq_mul, sub_self]
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hy
      obtain ⟨c, hc⟩ := hline _ hy
      rw [hc, dotProduct_smul, smul_eq_mul] at h0
      rw [hc, (mul_eq_zero.mp h0).resolve_right huz.ne', zero_smul]
    · have hE : Math3.A1.eigenspace A s = Submodule.span ℝ {z} := by
        ext v
        rw [Math3.A1.mem_eigenspace_iff, Submodule.mem_span_singleton]
        constructor
        · intro hv
          obtain ⟨c, hc⟩ := hline v hv
          exact ⟨c, hc.symm⟩
        · rintro ⟨c, rfl⟩
          rw [mulVec_smul, hAz, smul_comm]
      rw [Math3.A1.geomMult, hE, finrank_span_singleton hzne]
  · -- part 4
    rintro ⟨-, m, -, hAm⟩ μ hμ hne
    obtain ⟨w, hw0, hw⟩ := man_exists_eigvec hμ
    obtain ⟨hle, hge⟩ := man_norm_le_of_eigvec hA.1 hmax hw0 hw
    refine lt_of_le_of_ne hle fun hμs => hne ?_
    have hwn : (fun j => ‖w j‖) ≠ 0 := fun h => hw0 (funext fun j => by simpa using congrFun h j)
    have ha : A *ᵥ (fun j => ‖w j‖) = s • fun j => ‖w j‖ :=
      heq _ (fun j => norm_nonneg _) hwn fun i => by rw [← hμs]; exact hge i
    have hapos := hpos _ s (fun j => norm_nonneg _) hwn ha
    have hMw : ∀ i, ∑ j, ((A ^ m) i j : ℂ) * w j = μ ^ m * w i := fun i => by
      have h := congrFun (man_pow_mulVec hw m) i
      rw [man_map_ofReal_pow] at h
      exact h
    have hMa : ∀ i, ∑ j, (A ^ m) i j * ‖w j‖ = s ^ m * ‖w i‖ := fun i =>
      congrFun (man_pow_mulVec ha m) i
    obtain ⟨S, hS⟩ : ∃ S : ℂ, ∑ j, ((A ^ m) 0 j : ℂ) * w j = S := ⟨_, rfl⟩
    have hSn : ‖S‖ = ∑ j, (A ^ m) 0 j * ‖w j‖ := by
      rw [← hS, hMw 0, norm_mul, norm_pow, hμs, hMa 0]
    have hS0 : 0 < ‖S‖ := by
      rw [← hS, hMw 0, norm_mul, norm_pow, hμs]
      exact mul_pos (pow_pos hs m) (hapos 0)
    have hn : (‖S‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS0.ne'
    obtain ⟨θ, hθ⟩ : ∃ θ : ℂ, starRingEnd ℂ S / (‖S‖ : ℂ) = θ := ⟨_, rfl⟩
    have hθS : θ * S = (‖S‖ : ℂ) := by
      rw [← hθ, div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn, sq]
    have hθn : ‖θ‖ = 1 := by
      rw [← hθ, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hS0.le,
        div_self hS0.ne']
    have hre : ∑ j, (A ^ m) 0 j * (θ * w j).re = ‖S‖ := by
      have h := congrArg Complex.re hθS
      rw [Complex.ofReal_re] at h
      rw [← h, ← hS, Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm, Complex.re_ofReal_mul]
    have hterm : ∀ j, (θ * w j).re = ‖w j‖ := by
      have hnn : ∀ l ∈ Finset.univ, 0 ≤ (A ^ m) 0 l * (‖w l‖ - (θ * w l).re) := fun l _ =>
        mul_nonneg (hAm 0 l).le (sub_nonneg.mpr (by
          calc (θ * w l).re ≤ ‖θ * w l‖ := Complex.re_le_norm _
            _ = ‖w l‖ := by rw [norm_mul, hθn, one_mul]))
      have hsum : ∑ j, (A ^ m) 0 j * (‖w j‖ - (θ * w j).re) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [hre, ← hSn, sub_self]
      intro j
      rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j
        (Finset.mem_univ j)) with h | h
      · exact absurd h (hAm 0 j).ne'
      · linarith
    have hθw : ∀ j, θ * w j = (‖w j‖ : ℂ) := fun j => by
      have h := hterm j
      have hn' : ‖θ * w j‖ = ‖w j‖ := by rw [norm_mul, hθn, one_mul]
      rw [← hn'] at h ⊢
      have h0 := (Complex.nonneg_iff.mp (Complex.re_eq_norm.mp h)).2
      apply Complex.ext
      · rw [Complex.ofReal_re]
        exact h
      · rw [Complex.ofReal_im]
        exact h0.symm
    have hrow : μ * (‖w 0‖ : ℂ) = s * (‖w 0‖ : ℂ) := by
      have h1 := congrFun hw 0
      change ∑ j, (A 0 j : ℂ) * w j = μ * w 0 at h1
      have h2 := congrFun ha 0
      change ∑ j, A 0 j * ‖w j‖ = s * ‖w 0‖ at h2
      calc μ * (‖w 0‖ : ℂ) = θ * ∑ j, (A 0 j : ℂ) * w j := by rw [h1, ← hθw 0]; ring
        _ = ∑ j, (A 0 j : ℂ) * (‖w j‖ : ℂ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [← hθw j]; ring
        _ = s * (‖w 0‖ : ℂ) := by
            rw [← Complex.ofReal_mul, ← h2, Complex.ofReal_sum]
            simp only [Complex.ofReal_mul]
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (hapos 0).ne') hrow

/-- Let `A ≥ 0` be irreducible with Perron root `r`. For every `x > 0`,
`min_i (Ax)_i / x_i ≤ r ≤ max_i (Ax)_i / x_i`. In particular `r` lies between the least and the
largest row sum of `A`.

In Lean: `tx ≤ Ax ≤ Tx` for `x > 0` gives `t ≤ r ≤ T`. The least and the largest quotient
`(Ax)_i / x_i` are such bounds `t` and `T`, and for `x = (1, ..., 1)` they are the least and
the largest row sum. -/
@[book "cor:man-collatz-wielandt"]
theorem man_collatz_wielandt [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : ManIrreducible A)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {t T : ℝ} (ht : ∀ i, t * x i ≤ (A *ᵥ x) i)
    (hT : ∀ i, (A *ᵥ x) i ≤ T * x i) :
    t ≤ manRho (A.map Complex.ofReal) ∧ manRho (A.map Complex.ofReal) ≤ T := by
  obtain ⟨s, z, hs, hz, hAz, hmax, -, -⟩ := hA.exists_perron
  rw [man_manRho_eq hA.1 hs.le hz hAz hmax]
  refine ⟨hmax x t (fun i => (hx i).le) (fun h => (hx 0).ne' (by rw [h, Pi.zero_apply])) ht, ?_⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => z i / x i
  set c := z i₀ / x i₀ with hc
  have hzc : ∀ i, z i ≤ c * x i := fun i => (div_le_iff₀ (hx i)).mp (hi₀ i)
  have hc0 : 0 < c := div_pos (hz i₀) (hx i₀)
  have h1 : s * z i₀ ≤ c * (T * x i₀) := by
    calc s * z i₀ = (A *ᵥ z) i₀ := by rw [hAz, Pi.smul_apply, smul_eq_mul]
      _ ≤ (A *ᵥ (c • x)) i₀ := by
          change ∑ j, A i₀ j * z j ≤ ∑ j, A i₀ j * (c • x) j
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hzc j) (hA.1 i₀ j)
      _ = c * (A *ᵥ x) i₀ := by rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      _ ≤ c * (T * x i₀) := mul_le_mul_of_nonneg_left (hT i₀) hc0.le
  have h2 : z i₀ = c * x i₀ := by rw [hc, div_mul_cancel₀ _ (hx i₀).ne']
  rw [h2] at h1
  refine le_of_mul_le_mul_right ?_ (mul_pos hc0 (hx i₀))
  calc s * (c * x i₀) ≤ c * (T * x i₀) := h1
    _ = T * (c * x i₀) := by ring

end PerronFrobenius

end Math3.A2
