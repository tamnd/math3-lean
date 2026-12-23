/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Math3.Core

/-!
# C5 Chapter 12: Matrix Completion

The statements of Chapter 12 of C5 Data Analysis. A data matrix is a real matrix
`Y : Matrix (Fin m) (Fin n) ℝ`, and a set of observed positions is `Ω : Set (Fin m × Fin n)`.
The squared Frobenius norm `‖A‖_F²` is `mcpFrobSqBook A`, the sum of the squared entries. The
nuclear norm is the sum of the square roots of the eigenvalues of `AᵀA`, which are the singular
values of `A` together with some zeros. A singular value decomposition is given as data: a
matrix `U` with orthonormal columns, nonnegative values `σ` and a matrix `V` with orthonormal
columns, with `A = U diag(σ) Vᵀ`. The iterations of soft-impute and of alternating least
squares are sequences indexed by `ℕ` with the defining property of each step.

These statements are not stated here: prop:mcp-fazel, thm:mcp-subdifferential,
thm:mcp-variational, thm:mcp-svt, thm:mcp-recovery, prop:mcp-rpca. Also left out: the
Bernoulli model in def:mcp-sampling and the probabilities in prop:mcp-unrecoverable; part 3 of
thm:mcp-soft-impute (fixed points and limit points minimize `f`); parts 2 and 3 of
thm:mcp-als-descent. In thm:mcp-soft-impute the proximal inequality of singular value
thresholding is a hypothesis.
-/

namespace Math3.C5

open Finset Matrix Filter Topology
open scoped InnerProductSpace

/-! ### The nuclear norm and singular value thresholding -/

/-- **Definition (nuclear norm).** The nuclear norm of `A ∈ ℝ^{m×n}` is the sum of its singular
values, `‖A‖_* = ∑ᵢ σᵢ`.

In Lean: the sum runs over the `n` eigenvalues `λⱼ ≥ 0` of `AᵀA` and adds `√λⱼ`. The nonzero
terms are the nonzero singular values, so this is the same sum. -/
@[book "def:mcp-nuclear"]
noncomputable def mcpNuclearBook {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ j, √((isHermitian_conjTranspose_mul_self A).eigenvalues j)

/-- The nuclear norm is nonnegative. -/
theorem mcp_nuclear_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ mcpNuclearBook A :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- **Definition (singular value thresholding), the SVD.** A singular value decomposition
`A = U diag(σ) Vᵀ`, with `UᵀU = I`, `VᵀV = I` and `σ ≥ 0`.

In Lean: the inner size `r` is free, so compact and full decompositions are both allowed, and the
values `σ` need not be sorted. -/
@[book "def:mcp-svt"]
def MCPIsSvdBook {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (σ : Fin r → ℝ) (V : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 ≤ σ i) ∧ A = U * diagonal σ * Vᵀ

/-- **Definition (singular value thresholding), the shrinkage.** `S_λ(σ) = max(σ - λ, 0)`. -/
@[book "def:mcp-svt"]
noncomputable def mcpShrinkBook (lam s : ℝ) : ℝ := max (s - lam) 0

/-- **Definition (singular value thresholding).** For an SVD `A = U diag(σ) Vᵀ` and `λ ≥ 0`,
`D_λ(A) = U diag(S_λ(σ₁), ..., S_λ(σ_ν)) Vᵀ`. -/
@[book "def:mcp-svt"]
noncomputable def mcpSvtBook {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) (σ : Fin r → ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (lam : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  U * diagonal (fun i => mcpShrinkBook lam (σ i)) * Vᵀ

/-- The thresholded matrix comes with its own SVD, with the shrunk values. -/
theorem mcp_svt_svd {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ}
    {σ : Fin r → ℝ} {V : Matrix (Fin n) (Fin r) ℝ} (h : MCPIsSvdBook A U σ V) (lam : ℝ) :
    MCPIsSvdBook (mcpSvtBook U σ V lam) U (fun i => mcpShrinkBook lam (σ i)) V :=
  ⟨h.1, h.2.1, fun _ => le_max_right _ _, rfl⟩

/-- Thresholding at `λ = 0` returns the matrix. -/
theorem mcp_svt_zero {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ}
    {σ : Fin r → ℝ} {V : Matrix (Fin n) (Fin r) ℝ} (h : MCPIsSvdBook A U σ V) :
    mcpSvtBook U σ V 0 = A := by
  have e : (fun i => mcpShrinkBook 0 (σ i)) = σ :=
    funext fun i => by rw [mcpShrinkBook, sub_zero, max_eq_left (h.2.2.1 i)]
  rw [mcpSvtBook, e]
  exact h.2.2.2.symm

/-! ### Sampling -/

open Classical in
/-- **Definition (sampling operator).** `P_Ω(A)ᵢⱼ = Aᵢⱼ` for `(i, j) ∈ Ω` and `0` otherwise.

In Lean: `Ω` is any set of positions.

Partial: The Bernoulli model, where each position is in `Ω` independently with probability `q`, is
left out. -/
@[book "def:mcp-sampling"]
noncomputable def mcpSampleBook {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if (i, j) ∈ Ω then A i j else 0

/-- **Definition (sampling operator), complement.** `P_{Ω⊥} = I - P_Ω`. -/
@[book "def:mcp-sampling"]
noncomputable def mcpSampleComplBook {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  A - mcpSampleBook Ω A

theorem mcp_sample_mem {m n : ℕ} {Ω : Set (Fin m × Fin n)} {A : Matrix (Fin m) (Fin n) ℝ}
    {i : Fin m} {j : Fin n} (h : (i, j) ∈ Ω) : mcpSampleBook Ω A i j = A i j := by
  simp [mcpSampleBook, h]

theorem mcp_sample_not_mem {m n : ℕ} {Ω : Set (Fin m × Fin n)} {A : Matrix (Fin m) (Fin n) ℝ}
    {i : Fin m} {j : Fin n} (h : (i, j) ∉ Ω) : mcpSampleBook Ω A i j = 0 := by
  simp [mcpSampleBook, h]

theorem mcp_compl_mem {m n : ℕ} {Ω : Set (Fin m × Fin n)} {A : Matrix (Fin m) (Fin n) ℝ}
    {i : Fin m} {j : Fin n} (h : (i, j) ∈ Ω) : mcpSampleComplBook Ω A i j = 0 := by
  rw [mcpSampleComplBook, Matrix.sub_apply, mcp_sample_mem h, sub_self]

theorem mcp_compl_not_mem {m n : ℕ} {Ω : Set (Fin m × Fin n)} {A : Matrix (Fin m) (Fin n) ℝ}
    {i : Fin m} {j : Fin n} (h : (i, j) ∉ Ω) : mcpSampleComplBook Ω A i j = A i j := by
  rw [mcpSampleComplBook, Matrix.sub_apply, mcp_sample_not_mem h, sub_zero]

/-- `P_Ω + P_{Ω⊥} = I`. -/
theorem mcp_sample_add_compl {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) : mcpSampleBook Ω A + mcpSampleComplBook Ω A = A :=
  add_sub_cancel _ _

/-- `P_Ω` is idempotent. -/
theorem mcp_sample_idem {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) :
    mcpSampleBook Ω (mcpSampleBook Ω A) = mcpSampleBook Ω A := by
  ext i j
  by_cases h : (i, j) ∈ Ω
  · rw [mcp_sample_mem h]
  · rw [mcp_sample_not_mem h, mcp_sample_not_mem h]

/-- **Proposition (unrecoverable matrices), part 1.** If the position `(i₀, j₀)` is not
observed, then `M = e_{i₀} e_{j₀}ᵀ` is not zero and `P_Ω(M) = P_Ω(0)`, so no rule that maps the
samples to a matrix returns both `M` for `M` and `0` for `0`.

In Lean: the position is any unobserved `(i₀, j₀)`, not only `(1, 1)`. -/
@[book "prop:mcp-unrecoverable"]
theorem mcp_unrecoverable_single_book {m n : ℕ} (Ω : Set (Fin m × Fin n)) {i₀ : Fin m}
    {j₀ : Fin n} (h : (i₀, j₀) ∉ Ω) :
    Matrix.single i₀ j₀ (1 : ℝ) ≠ 0 ∧
      mcpSampleBook Ω (Matrix.single i₀ j₀ 1) = mcpSampleBook Ω 0 ∧
      ¬ ∃ R : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ,
        R (mcpSampleBook Ω (Matrix.single i₀ j₀ 1)) = Matrix.single i₀ j₀ 1 ∧
          R (mcpSampleBook Ω 0) = 0 := by
  have hne : Matrix.single i₀ j₀ (1 : ℝ) ≠ 0 := fun h0 => by
    have := congrFun (congrFun h0 i₀) j₀
    rw [Matrix.single_apply_same, Matrix.zero_apply] at this
    exact one_ne_zero this
  have hs : mcpSampleBook Ω (Matrix.single i₀ j₀ 1) = mcpSampleBook Ω 0 := by
    ext i j
    by_cases hij : (i, j) ∈ Ω
    · rw [mcp_sample_mem hij, mcp_sample_mem hij, Matrix.zero_apply]
      refine Matrix.single_apply_of_ne _ _ _ _ _ fun hh => h ?_
      rw [hh.1, hh.2]
      exact hij
    · rw [mcp_sample_not_mem hij, mcp_sample_not_mem hij]
  refine ⟨hne, hs, fun ⟨R, h1, h2⟩ => hne ?_⟩
  rw [← h1, hs, h2]

/-- **Proposition (unrecoverable matrices), part 2.** If `Ω` has no position in row `i` and
row `i` of `M` is not zero, then the matrix `M'` that doubles row `i` of `M` has `M' ≠ M`,
`rank M' = rank M` and `P_Ω(M') = P_Ω(M)`.

In Lean: the second part, for a set `Ω` with no position in row `i`.

Partial: The probabilities `1 - q` and `(1 - q)^n` of the two events under the Bernoulli model are
left out. -/
@[book "prop:mcp-unrecoverable"]
theorem mcp_unrecoverable_row_book {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (M : Matrix (Fin m) (Fin n) ℝ) {i : Fin m} (hΩ : ∀ j, (i, j) ∉ Ω) (hM : M i ≠ 0) :
    M.updateRow i ((2 : ℝ) • M i) ≠ M ∧ (M.updateRow i ((2 : ℝ) • M i)).rank = M.rank ∧
      mcpSampleBook Ω (M.updateRow i ((2 : ℝ) • M i)) = mcpSampleBook Ω M := by
  refine ⟨fun h => hM ?_, ?_, ?_⟩
  · have h1 := congrFun h i
    rw [updateRow_self] at h1
    calc M i = (2 : ℝ) • M i - M i := by rw [two_smul, add_sub_cancel_right]
      _ = 0 := by rw [h1, sub_self]
  · have hD : M.updateRow i ((2 : ℝ) • M i) =
        diagonal (fun k => if k = i then (2 : ℝ) else 1) * M := by
      ext k j
      rw [diagonal_mul]
      by_cases hk : k = i
      · subst hk
        simp
      · rw [updateRow_ne hk]
        simp [hk]
    rw [hD, rank_mul_eq_right_of_isUnit_det _ _ ?_]
    rw [det_diagonal]
    exact isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun k _ => by split_ifs <;> norm_num)
  · ext k j
    by_cases h : (k, j) ∈ Ω
    · have hk : k ≠ i := fun hk => hΩ j (hk ▸ h)
      rw [mcp_sample_mem h, mcp_sample_mem h, updateRow_ne hk]
    · rw [mcp_sample_not_mem h, mcp_sample_not_mem h]

/-! ### Coherence -/

/-- The squared norm `‖P_U eᵢ‖²` of the projection of a standard basis vector. -/
noncomputable def mcpProjSq {n : ℕ} (U : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    [U.HasOrthogonalProjection] (i : Fin n) : ℝ :=
  ‖U.starProjection (EuclideanSpace.single i 1)‖ ^ 2

/-- **Definition (coherence).** For a subspace `U ⊆ ℝⁿ` of dimension `r ≥ 1`,
`μ(U) = (n / r) maxᵢ ‖P_U eᵢ‖²`.

In Lean: the maximum is the supremum over `i`, and `r` is the dimension of `U`. The bounds
`1 ≤ μ(U) ≤ n / r` are `mcp_coherence_bounds`. -/
@[book "def:mcp-incoherence"]
noncomputable def mcpCoherenceBook {n : ℕ} (U : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    [U.HasOrthogonalProjection] : ℝ :=
  (n / Module.finrank ℝ U) * ⨆ i, mcpProjSq U i

/-- `∑ᵢ ‖P_U eᵢ‖² = dim U`. -/
theorem mcp_sum_projSq {n : ℕ} (U : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    [U.HasOrthogonalProjection] : ∑ i, mcpProjSq U i = Module.finrank ℝ U := by
  let b := stdOrthonormalBasis ℝ U
  have h1 : ∀ i, mcpProjSq U i = ∑ k, ⟪(b k : EuclideanSpace ℝ (Fin n)),
      EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ ^ 2 := fun i => by
    rw [mcpProjSq, Submodule.starProjection_apply, Submodule.norm_coe,
      ← b.sum_sq_inner_right]
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      EuclideanSpace.basisFun_apply]
  have h2 : ∀ k, ∑ i, ⟪(b k : EuclideanSpace ℝ (Fin n)),
      EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ ^ 2 = 1 := fun k => by
    rw [(EuclideanSpace.basisFun (Fin n) ℝ).sum_sq_inner_left, Submodule.norm_coe,
      b.orthonormal.1 k, one_pow]
  simp only [h1]
  rw [sum_comm]
  simp only [h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The coherence of a subspace of dimension `r ≥ 1` in `ℝⁿ` satisfies `1 ≤ μ(U) ≤ n / r`
(the bounds stated in the definition of coherence). -/
theorem mcp_coherence_bounds {n : ℕ} (U : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    [U.HasOrthogonalProjection] (hr : 1 ≤ Module.finrank ℝ U) :
    1 ≤ mcpCoherenceBook U ∧ mcpCoherenceBook U ≤ n / Module.finrank ℝ U := by
  have hrn : Module.finrank ℝ U ≤ n := by
    have := Submodule.finrank_le U
    rwa [finrank_euclideanSpace_fin] at this
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hg1 : ∀ i, mcpProjSq U i ≤ 1 := fun i => by
    have h := U.norm_starProjection_apply_le (EuclideanSpace.single i (1 : ℝ))
    have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
    rw [h1] at h
    exact pow_le_one₀ (norm_nonneg _) h
  have hbdd : BddAbove (Set.range (mcpProjSq U)) := (Set.finite_range _).bddAbove
  have hS1 : ⨆ i, mcpProjSq U i ≤ 1 := ciSup_le hg1
  have hS2 : (Module.finrank ℝ U : ℝ) ≤ n * ⨆ i, mcpProjSq U i := by
    calc (Module.finrank ℝ U : ℝ) = ∑ i, mcpProjSq U i := (mcp_sum_projSq U).symm
      _ ≤ ∑ _i : Fin n, ⨆ i, mcpProjSq U i := sum_le_sum fun i _ => le_ciSup hbdd i
      _ = n * ⨆ i, mcpProjSq U i := by simp
  have hrpos : (0 : ℝ) < Module.finrank ℝ U := by exact_mod_cast hr
  refine ⟨?_, ?_⟩
  · rw [mcpCoherenceBook, div_mul_eq_mul_div, le_div_iff₀ hrpos, one_mul]
    exact hS2
  · rw [mcpCoherenceBook]
    calc (n / Module.finrank ℝ U : ℝ) * ⨆ i, mcpProjSq U i ≤ n / Module.finrank ℝ U * 1 :=
          mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ = n / Module.finrank ℝ U := mul_one _

/-! ### Soft-impute -/

/-- The squared Frobenius norm `‖A‖_F² = ∑ᵢⱼ Aᵢⱼ²`. -/
noncomputable def mcpFrobSqBook {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 2

theorem mcp_frob_nonneg {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ mcpFrobSqBook A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- The objective `f(Z) = ½ ‖P_Ω(Y - Z)‖_F² + λ ‖Z‖_*` of the chapter. -/
noncomputable def mcpObjBook {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (Y : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (Z : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  mcpFrobSqBook (mcpSampleBook Ω (Y - Z)) / 2 + lam * mcpNuclearBook Z

/-- **Definition (soft-impute).** From `Z₀`, repeat
`Z_{k+1} = D_λ(P_Ω(Y) + P_{Ω⊥}(Z_k))`.

In Lean: a sequence `Z` is a run of soft-impute when each step is the thresholding of
`P_Ω(Y) + P_{Ω⊥}(Z_k)` along some SVD of it. -/
@[book "def:mcp-soft-impute"]
def MCPSoftImputeBook {m n : ℕ} (Ω : Set (Fin m × Fin n)) (Y : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (Z : ℕ → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ k, ∃ (r : ℕ) (U : Matrix (Fin m) (Fin r) ℝ) (σ : Fin r → ℝ) (V : Matrix (Fin n) (Fin r) ℝ),
    MCPIsSvdBook (mcpSampleBook Ω Y + mcpSampleComplBook Ω (Z k)) U σ V ∧
      Z (k + 1) = mcpSvtBook U σ V lam

theorem mcp_major_eq {m n : ℕ} (Ω : Set (Fin m × Fin n)) (Y W : Matrix (Fin m) (Fin n) ℝ) :
    mcpSampleBook Ω Y + mcpSampleComplBook Ω W - W = mcpSampleBook Ω (Y - W) := by
  ext i j
  by_cases h : (i, j) ∈ Ω
  · simp only [Matrix.sub_apply, Matrix.add_apply, mcp_sample_mem h, mcp_compl_mem h]
    ring
  · simp only [Matrix.sub_apply, Matrix.add_apply, mcp_sample_not_mem h, mcp_compl_not_mem h]
    ring

theorem mcp_major_le {m n : ℕ} (Ω : Set (Fin m × Fin n)) (Y W Z : Matrix (Fin m) (Fin n) ℝ) :
    mcpFrobSqBook (mcpSampleBook Ω (Y - Z)) ≤
      mcpFrobSqBook (mcpSampleBook Ω Y + mcpSampleComplBook Ω W - Z) := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases h : (i, j) ∈ Ω
  · simp only [Matrix.sub_apply, Matrix.add_apply, mcp_sample_mem h, mcp_compl_mem h, add_zero,
      le_refl]
  · simp only [Matrix.sub_apply, Matrix.add_apply, mcp_sample_not_mem h, mcp_compl_not_mem h]
    nlinarith [sq_nonneg (W i j - Z i j)]

/-- **Theorem (soft-impute decreases the objective), part 1.** For the iterates of soft-impute,
`f(Z_{k+1}) ≤ f(Z_k) - ½ ‖Z_{k+1} - Z_k‖_F²`.

In Lean: the proximal property of thresholding with its quadratic margin,
`½‖A - D_λ(A)‖² + λ‖D_λ(A)‖_* + ½‖D_λ(A) - W‖² ≤ ½‖A - W‖² + λ‖W‖_*` for all `W`, which is the
strong form of thm:mcp-svt, is the hypothesis `hprox` and is not proved here.

Partial: The proximal property of thresholding is a hypothesis, and its proof is left out. Part 3,
that a fixed point and each limit point minimize `f`, is left out too. -/
theorem mcp_soft_impute_descent_book {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (Y : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} {Z : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hZ : MCPSoftImputeBook Ω Y lam Z)
    (hprox : ∀ (A W : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) (U : Matrix (Fin m) (Fin r) ℝ)
      (σ : Fin r → ℝ) (V : Matrix (Fin n) (Fin r) ℝ), MCPIsSvdBook A U σ V →
        mcpFrobSqBook (A - mcpSvtBook U σ V lam) / 2 + lam * mcpNuclearBook (mcpSvtBook U σ V lam)
          + mcpFrobSqBook (mcpSvtBook U σ V lam - W) / 2 ≤
            mcpFrobSqBook (A - W) / 2 + lam * mcpNuclearBook W)
    (k : ℕ) :
    mcpObjBook Ω Y lam (Z (k + 1)) ≤
      mcpObjBook Ω Y lam (Z k) - mcpFrobSqBook (Z (k + 1) - Z k) / 2 := by
  obtain ⟨r, U, σ, V, hsvd, hk⟩ := hZ k
  have h1 := hprox _ (Z k) r U σ V hsvd
  rw [← hk, mcp_major_eq] at h1
  have h2 := mcp_major_le Ω Y (Z k) (Z (k + 1))
  rw [mcpObjBook, mcpObjBook]
  linarith

/-- **Theorem (soft-impute decreases the objective), part 2.** If `f* ≤ f` everywhere, then
`∑_{k < K} ‖Z_{k+1} - Z_k‖_F² ≤ 2 (f(Z₀) - f*)` for every `K`.

In Lean: under the same hypothesis `hprox` as part 1. -/
theorem mcp_soft_impute_sum_book {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (Y : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} {Z : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hZ : MCPSoftImputeBook Ω Y lam Z)
    (hprox : ∀ (A W : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) (U : Matrix (Fin m) (Fin r) ℝ)
      (σ : Fin r → ℝ) (V : Matrix (Fin n) (Fin r) ℝ), MCPIsSvdBook A U σ V →
        mcpFrobSqBook (A - mcpSvtBook U σ V lam) / 2 + lam * mcpNuclearBook (mcpSvtBook U σ V lam)
          + mcpFrobSqBook (mcpSvtBook U σ V lam - W) / 2 ≤
            mcpFrobSqBook (A - W) / 2 + lam * mcpNuclearBook W)
    {fstar : ℝ} (hf : ∀ W, fstar ≤ mcpObjBook Ω Y lam W) (K : ℕ) :
    ∑ k ∈ range K, mcpFrobSqBook (Z (k + 1) - Z k) ≤ 2 * (mcpObjBook Ω Y lam (Z 0) - fstar) := by
  have h : ∀ K, ∑ k ∈ range K, mcpFrobSqBook (Z (k + 1) - Z k) ≤
      2 * (mcpObjBook Ω Y lam (Z 0) - mcpObjBook Ω Y lam (Z K)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ]
      have := mcp_soft_impute_descent_book Ω Y hZ hprox K
      linarith
  have := hf (Z K)
  linarith [h K]

/-- **Theorem (soft-impute decreases the objective), part 2, summability.** For `λ ≥ 0` the
series `∑_k ‖Z_{k+1} - Z_k‖_F²` converges.

In Lean: under the same hypothesis `hprox` as part 1, with `f* = 0`. -/
theorem mcp_soft_impute_summable_book {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (Y : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {Z : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hZ : MCPSoftImputeBook Ω Y lam Z)
    (hprox : ∀ (A W : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) (U : Matrix (Fin m) (Fin r) ℝ)
      (σ : Fin r → ℝ) (V : Matrix (Fin n) (Fin r) ℝ), MCPIsSvdBook A U σ V →
        mcpFrobSqBook (A - mcpSvtBook U σ V lam) / 2 + lam * mcpNuclearBook (mcpSvtBook U σ V lam)
          + mcpFrobSqBook (mcpSvtBook U σ V lam - W) / 2 ≤
            mcpFrobSqBook (A - W) / 2 + lam * mcpNuclearBook W) :
    Summable fun k => mcpFrobSqBook (Z (k + 1) - Z k) :=
  summable_of_sum_range_le (fun _ => mcp_frob_nonneg _)
    (mcp_soft_impute_sum_book Ω Y hZ hprox (fstar := 0)
      (fun W => add_nonneg (div_nonneg (mcp_frob_nonneg _) zero_le_two)
        (mul_nonneg hlam (mcp_nuclear_nonneg W))))

/-! ### Alternating least squares -/

/-- **Definition (alternating least squares), the objective.**
`F(U, V) = ½ ‖P_Ω(Y - UVᵀ)‖_F² + (λ/2)(‖U‖_F² + ‖V‖_F²)` for `U ∈ ℝ^{m×k}`, `V ∈ ℝ^{n×k}`. -/
@[book "def:mcp-als"]
noncomputable def mcpAlsObjBook {m n k : ℕ} (Ω : Set (Fin m × Fin n))
    (Y : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (U : Matrix (Fin m) (Fin k) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  mcpFrobSqBook (mcpSampleBook Ω (Y - U * Vᵀ)) / 2 + lam / 2 * (mcpFrobSqBook U + mcpFrobSqBook V)

/-- **Definition (alternating least squares).** From `V₀`, repeat: `U_{t+1}` minimizes
`F(·, V_t)`, then `V_{t+1}` minimizes `F(U_{t+1}, ·)`.

In Lean: sequences `U` and `V` form a run of ALS when each half step is a minimizer. -/
@[book "def:mcp-als"]
def MCPAlsBook {m n k : ℕ} (Ω : Set (Fin m × Fin n)) (Y : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    (U : ℕ → Matrix (Fin m) (Fin k) ℝ) (V : ℕ → Matrix (Fin n) (Fin k) ℝ) : Prop :=
  ∀ t, (∀ U', mcpAlsObjBook Ω Y lam (U (t + 1)) (V t) ≤ mcpAlsObjBook Ω Y lam U' (V t)) ∧
    ∀ V', mcpAlsObjBook Ω Y lam (U (t + 1)) (V (t + 1)) ≤ mcpAlsObjBook Ω Y lam (U (t + 1)) V'

open Classical in
/-- The design `V_i` of row `i`: the rows `j ∈ Ωᵢ` of `V`, with the other rows set to zero. -/
noncomputable def mcpRowDesign {m n k : ℕ} (Ω : Set (Fin m × Fin n))
    (V : Matrix (Fin n) (Fin k) ℝ) (i : Fin m) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun j l => if (i, j) ∈ Ω then V j l else 0

open Classical in
/-- The response `y_i` of row `i`: the entries `Yᵢⱼ`, `j ∈ Ωᵢ`, with the others set to zero. -/
noncomputable def mcpRowResponse {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (Y : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : Fin n → ℝ :=
  fun j => if (i, j) ∈ Ω then Y i j else 0

/-- The ridge estimate `(XᵀX + λI)⁻¹ Xᵀ y`. -/
noncomputable def mcpRidge {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) (lam : ℝ) :
    Fin k → ℝ :=
  (Xᵀ * X + lam • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ *ᵥ (Xᵀ *ᵥ y)

/-- The ALS update of `U`: row `i` is `(V_iᵀ V_i + λI)⁻¹ V_iᵀ y_i`. -/
noncomputable def mcpAlsRow {m n k : ℕ} (Ω : Set (Fin m × Fin n))
    (Y : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) (lam : ℝ) :
    Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i => mcpRidge (mcpRowDesign Ω V i) (mcpRowResponse Ω Y i) lam

theorem mcp_ridge_posDef {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (Xᵀ * X + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := by
  have h : (Xᵀ * X).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self X
  exact Matrix.PosDef.posSemidef_add h (Matrix.PosDef.one.smul hlam)

theorem mcp_quad_expand {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (r : Fin n → ℝ)
    (d : Fin k → ℝ) :
    (r - X *ᵥ d) ⬝ᵥ (r - X *ᵥ d) = r ⬝ᵥ r - 2 * ((Xᵀ *ᵥ r) ⬝ᵥ d) + (X *ᵥ d) ⬝ᵥ (X *ᵥ d) := by
  have h : r ⬝ᵥ (X *ᵥ d) = (Xᵀ *ᵥ r) ⬝ᵥ d := by rw [dotProduct_mulVec, mulVec_transpose]
  have h' : (X *ᵥ d) ⬝ᵥ r = (Xᵀ *ᵥ r) ⬝ᵥ d := by rw [dotProduct_comm, h]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h, h']
  ring

theorem mcp_ridge_expand {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (b : Fin k → ℝ) :
    (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) + lam * (b ⬝ᵥ b) =
      (y - X *ᵥ mcpRidge X y lam) ⬝ᵥ (y - X *ᵥ mcpRidge X y lam) +
        lam * (mcpRidge X y lam ⬝ᵥ mcpRidge X y lam) +
        ((X *ᵥ (b - mcpRidge X y lam)) ⬝ᵥ (X *ᵥ (b - mcpRidge X y lam)) +
          lam * ((b - mcpRidge X y lam) ⬝ᵥ (b - mcpRidge X y lam))) := by
  have hM : (Xᵀ * X + lam • (1 : Matrix (Fin k) (Fin k) ℝ)) *
      (Xᵀ * X + lam • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (mcp_ridge_posDef X hlam).isUnit)
  have hbh : (Xᵀ * X + lam • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ mcpRidge X y lam = Xᵀ *ᵥ y := by
    rw [mcpRidge, mulVec_mulVec, hM, one_mulVec]
  generalize mcpRidge X y lam = bh at hbh ⊢
  have hb : b = bh + (b - bh) := by abel
  generalize b - bh = d at hb ⊢
  subst hb
  have hc : (Xᵀ *ᵥ (y - X *ᵥ bh)) ⬝ᵥ d = lam * (bh ⬝ᵥ d) := by
    have h1 : Xᵀ *ᵥ (y - X *ᵥ bh) = lam • bh := by
      rw [mulVec_sub, ← hbh, mulVec_mulVec]
      simp [add_mulVec, smul_mulVec]
    rw [h1, smul_dotProduct, smul_eq_mul]
  rw [mulVec_add, sub_add_eq_sub_sub, mcp_quad_expand, hc]
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm d bh]
  ring

theorem mcp_frob_rows {m k : ℕ} (W : Matrix (Fin m) (Fin k) ℝ) :
    mcpFrobSqBook W = ∑ i, W i ⬝ᵥ W i :=
  sum_congr rfl fun i _ => by simp only [dotProduct, sq]

theorem mcp_row_split {m n k : ℕ} (Ω : Set (Fin m × Fin n)) (Y : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) :
    mcpFrobSqBook (mcpSampleBook Ω (Y - U * Vᵀ)) =
      ∑ i, (mcpRowResponse Ω Y i - mcpRowDesign Ω V i *ᵥ U i) ⬝ᵥ
        (mcpRowResponse Ω Y i - mcpRowDesign Ω V i *ᵥ U i) := by
  refine sum_congr rfl fun i _ => ?_
  simp only [dotProduct]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : (i, j) ∈ Ω
  · have e1 : (mcpRowDesign Ω V i *ᵥ U i) j = (U * Vᵀ) i j := by
      simp only [mulVec, dotProduct, mcpRowDesign, Matrix.of_apply, h, ↓reduceIte,
        Matrix.mul_apply, Matrix.transpose_apply]
      exact sum_congr rfl fun l _ => mul_comm _ _
    rw [mcp_sample_mem h, Matrix.sub_apply, Pi.sub_apply, e1, sq]
    simp only [mcpRowResponse, h, ↓reduceIte]
  · have e1 : (mcpRowDesign Ω V i *ᵥ U i) j = 0 := by
      simp only [mulVec, dotProduct, mcpRowDesign, Matrix.of_apply, h, ↓reduceIte, zero_mul,
        sum_const_zero]
    rw [mcp_sample_not_mem h, Pi.sub_apply, e1]
    simp only [mcpRowResponse, h, ↓reduceIte]
    ring

/-- **Proposition (each row is a ridge regression), the factor `U`.** For fixed `V` and
`λ > 0`, the minimizer of `F(·, V)` is unique, and its row `i` is
`uᵢ = (V_iᵀ V_i + λI)⁻¹ V_iᵀ y_i`.

In Lean: `V_i` keeps all `n` rows of `V` but sets the rows `j ∉ Ωᵢ` to zero, and `y_i` sets the
entries `j ∉ Ωᵢ` to zero; this changes neither `V_iᵀ V_i` nor `V_iᵀ y_i`. The statement says
that `mcpAlsRow` is a minimizer and that any `U` with the same value equals it. -/
@[book "prop:mcp-als-ridge"]
theorem mcp_als_ridge_book {m n k : ℕ} (Ω : Set (Fin m × Fin n)) (Y : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) {lam : ℝ} (hlam : 0 < lam) (U : Matrix (Fin m) (Fin k) ℝ) :
    mcpAlsObjBook Ω Y lam (mcpAlsRow Ω Y V lam) V ≤ mcpAlsObjBook Ω Y lam U V ∧
      (mcpAlsObjBook Ω Y lam U V = mcpAlsObjBook Ω Y lam (mcpAlsRow Ω Y V lam) V →
        U = mcpAlsRow Ω Y V lam) := by
  have hF : ∀ W : Matrix (Fin m) (Fin k) ℝ, mcpAlsObjBook Ω Y lam W V =
      (∑ i, ((mcpRowResponse Ω Y i - mcpRowDesign Ω V i *ᵥ W i) ⬝ᵥ
        (mcpRowResponse Ω Y i - mcpRowDesign Ω V i *ᵥ W i) + lam * (W i ⬝ᵥ W i))) / 2 +
        lam / 2 * mcpFrobSqBook V := by
    intro W
    rw [mcpAlsObjBook, mcp_row_split, mcp_frob_rows W, sum_add_distrib, ← mul_sum]
    ring
  have hU : ∀ i, mcpAlsRow Ω Y V lam i = mcpRidge (mcpRowDesign Ω V i) (mcpRowResponse Ω Y i) lam :=
    fun _ => rfl
  have hq := fun i => mcp_ridge_expand (mcpRowDesign Ω V i) (mcpRowResponse Ω Y i) hlam (U i)
  have hqnn : ∀ i, 0 ≤ (mcpRowDesign Ω V i *ᵥ (U i - mcpAlsRow Ω Y V lam i)) ⬝ᵥ
      (mcpRowDesign Ω V i *ᵥ (U i - mcpAlsRow Ω Y V lam i)) +
      lam * ((U i - mcpAlsRow Ω Y V lam i) ⬝ᵥ (U i - mcpAlsRow Ω Y V lam i)) := fun i =>
    add_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _)
      (mul_nonneg hlam.le (sum_nonneg fun _ _ => mul_self_nonneg _))
  rw [hF, hF]
  simp only [hU] at hqnn ⊢
  simp only [hq]
  have hsum := sum_nonneg fun i (_ : i ∈ univ) => hqnn i
  have hsum' := hsum
  simp only [sum_add_distrib] at hsum' ⊢
  refine ⟨by linarith, fun heq => ?_⟩
  have hs := (sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ univ) => hqnn i).mp
    (by simp only [sum_add_distrib]; linarith)
  ext i l
  have h0 := hs i (mem_univ i)
  have hd1 : 0 ≤ (mcpRowDesign Ω V i *ᵥ
      (U i - mcpRidge (mcpRowDesign Ω V i) (mcpRowResponse Ω Y i) lam)) ⬝ᵥ
      (mcpRowDesign Ω V i *ᵥ
        (U i - mcpRidge (mcpRowDesign Ω V i) (mcpRowResponse Ω Y i) lam)) :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  have hn : 0 ≤ (U i - mcpRidge (mcpRowDesign Ω V i) (mcpRowResponse Ω Y i) lam) ⬝ᵥ
      (U i - mcpRidge (mcpRowDesign Ω V i) (mcpRowResponse Ω Y i) lam) :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  have hl : lam * ((U i - mcpRidge (mcpRowDesign Ω V i) (mcpRowResponse Ω Y i) lam) ⬝ᵥ
      (U i - mcpRidge (mcpRowDesign Ω V i) (mcpRowResponse Ω Y i) lam)) = 0 :=
    le_antisymm (by linarith) (mul_nonneg hlam.le hn)
  have hd2 := (mul_eq_zero.mp hl).resolve_left hlam.ne'
  have := congrFun (dotProduct_self_eq_zero.mp hd2) l
  rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
  exact this

theorem mcp_sample_transpose {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) :
    mcpSampleBook (Prod.swap ⁻¹' Ω) Aᵀ = (mcpSampleBook Ω A)ᵀ := by
  ext j i
  by_cases h : (i, j) ∈ Ω
  · have h' : (j, i) ∈ Prod.swap ⁻¹' Ω := h
    rw [mcp_sample_mem h', Matrix.transpose_apply, Matrix.transpose_apply, mcp_sample_mem h]
  · have h' : (j, i) ∉ Prod.swap ⁻¹' Ω := h
    rw [mcp_sample_not_mem h', Matrix.transpose_apply, mcp_sample_not_mem h]

theorem mcp_frob_transpose {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    mcpFrobSqBook Aᵀ = mcpFrobSqBook A := by
  simp only [mcpFrobSqBook, Matrix.transpose_apply]
  exact sum_comm

/-- `F(U, V)` for `Y` and `Ω` is `F(V, U)` for `Yᵀ` and the transposed positions. -/
theorem mcp_als_obj_transpose {m n k : ℕ} (Ω : Set (Fin m × Fin n))
    (Y : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (U : Matrix (Fin m) (Fin k) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) :
    mcpAlsObjBook Ω Y lam U V = mcpAlsObjBook (Prod.swap ⁻¹' Ω) Yᵀ lam V U := by
  have hT : Yᵀ - V * Uᵀ = (Y - U * Vᵀ)ᵀ := by
    rw [transpose_sub, transpose_mul, transpose_transpose]
  rw [mcpAlsObjBook, mcpAlsObjBook, hT, mcp_sample_transpose, mcp_frob_transpose, add_comm
    (mcpFrobSqBook V)]

/-- **Proposition (each row is a ridge regression), the factor `V`.** For fixed `U` and
`λ > 0`, the minimizer of `F(U, ·)` is unique, and its row `j` is the ridge regression of
column `j` of `Y` on the rows `i` of `U` with `(i, j) ∈ Ω`.

In Lean: this minimizer is `mcpAlsRow` for `Yᵀ` and the transposed positions, with `U` as the
fixed factor. -/
@[book "prop:mcp-als-ridge"]
theorem mcp_als_ridge_col_book {m n k : ℕ} (Ω : Set (Fin m × Fin n))
    (Y : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin k) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (V : Matrix (Fin n) (Fin k) ℝ) :
    mcpAlsObjBook Ω Y lam U (mcpAlsRow (Prod.swap ⁻¹' Ω) Yᵀ U lam) ≤ mcpAlsObjBook Ω Y lam U V ∧
      (mcpAlsObjBook Ω Y lam U V =
          mcpAlsObjBook Ω Y lam U (mcpAlsRow (Prod.swap ⁻¹' Ω) Yᵀ U lam) →
        V = mcpAlsRow (Prod.swap ⁻¹' Ω) Yᵀ U lam) := by
  rw [mcp_als_obj_transpose Ω Y lam U V, mcp_als_obj_transpose Ω Y lam U]
  exact mcp_als_ridge_book (Prod.swap ⁻¹' Ω) Yᵀ U hlam V

theorem mcp_als_nonneg {m n k : ℕ} (Ω : Set (Fin m × Fin n)) (Y : Matrix (Fin m) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (U : Matrix (Fin m) (Fin k) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) :
    0 ≤ mcpAlsObjBook Ω Y lam U V :=
  add_nonneg (div_nonneg (mcp_frob_nonneg _) zero_le_two)
    (mul_nonneg (div_nonneg hlam zero_le_two) (add_nonneg (mcp_frob_nonneg _) (mcp_frob_nonneg _)))

/-- **Theorem (ALS decreases the objective), part 1.** For a run of ALS,
`F(U_{t+1}, V_{t+1}) ≤ F(U_{t+1}, V_t) ≤ F(U_t, V_t)`.

In Lean: this holds for every `t`, including `t = 0`.

Partial: Parts 2 and 3, on the relation between the least values of `F` and `f`, are left out. -/
@[book "thm:mcp-als-descent"]
theorem mcp_als_descent_book {m n k : ℕ} (Ω : Set (Fin m × Fin n))
    (Y : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} {U : ℕ → Matrix (Fin m) (Fin k) ℝ}
    {V : ℕ → Matrix (Fin n) (Fin k) ℝ} (hA : MCPAlsBook Ω Y lam U V) (t : ℕ) :
    mcpAlsObjBook Ω Y lam (U (t + 1)) (V (t + 1)) ≤ mcpAlsObjBook Ω Y lam (U (t + 1)) (V t) ∧
      mcpAlsObjBook Ω Y lam (U (t + 1)) (V t) ≤ mcpAlsObjBook Ω Y lam (U t) (V t) :=
  ⟨(hA t).2 (V t), (hA t).1 (U t)⟩

/-- **Theorem (ALS decreases the objective), part 1, convergence.** For `λ ≥ 0` the values
`F(U_t, V_t)` of a run of ALS converge. -/
@[book "thm:mcp-als-descent"]
theorem mcp_als_converges_book {m n k : ℕ} (Ω : Set (Fin m × Fin n))
    (Y : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {U : ℕ → Matrix (Fin m) (Fin k) ℝ}
    {V : ℕ → Matrix (Fin n) (Fin k) ℝ} (hA : MCPAlsBook Ω Y lam U V) :
    ∃ L, Tendsto (fun t => mcpAlsObjBook Ω Y lam (U t) (V t)) atTop (𝓝 L) := by
  have hanti : Antitone fun t => mcpAlsObjBook Ω Y lam (U t) (V t) :=
    antitone_nat_of_succ_le fun t => ((hA t).2 (V t)).trans ((hA t).1 (U t))
  have hbdd : BddBelow (Set.range fun t => mcpAlsObjBook Ω Y lam (U t) (V t)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact mcp_als_nonneg Ω Y hlam _ _
  exact ⟨_, tendsto_atTop_ciInf hanti hbdd⟩

end Math3.C5
