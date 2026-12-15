/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.EReal.Basic
import Math3.A1.Ch10Orthogonality
import Math3.A1.Ch11LeastSquares
import Math3.A1.Ch12Symmetric

/-!
# A1 Chapter 13: The singular value decomposition

This module states and proves the results of Chapter 13 of the volume A1. A real `m × n` matrix
is `A : Mat m n`, and an orthogonal matrix is `IsOrthogonalMatrix Q` (`Qᵀ Q = I`) of Chapter 10.
The book numbers singular values from `1`; here the index starts at `0`, so `σ₁` of the book is
`svdValue A 0`.

* `svdValue A k` is the singular value `√λ_k`, with `λ₀ ≥ λ₁ ≥ ⋯` the eigenvalues of `AᵀA`. It
  agrees with `LinearMap.singularValues` of Mathlib.
* `svdSigma m n s` is the `m × n` matrix `Σ` with `s i` on the diagonal, and `IsSVD A U s V r`
  says `A = U Σ Vᵀ` with `U`, `V` orthogonal and `s₀ ≥ ⋯ ≥ s_{r-1} > 0` the nonzero entries.
  Every matrix has one, with `s = svdValue A` and `r = rank A`, and every SVD has these values.
* `specNorm A` and `frobNorm A` are the spectral and the Frobenius norm. They agree with the
  norms of Mathlib on matrices, and they are `σ₁` and `√(σ₁² + ⋯ + σ_p²)`.
* `svdPinv U s V` is the pseudoinverse `V Σ⁺ Uᵀ`, which gives the shortest least squares
  solution.
* `svdTrunc U s V k` is the truncated sum `A_k`. The Eckart-Young theorem says it is a best
  approximation of rank `k`, and the Weyl inequality for singular values follows.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Matrix Finset

namespace Math3.A1

variable {m n : ℕ}

/-! ### The diagonal matrix `Σ` -/

/-- The `m × n` matrix `Σ` with `s i` in place `(i, i)` and zeros elsewhere. -/
def svdSigma (m n : ℕ) (s : ℕ → ℝ) : Mat m n :=
  Matrix.of fun i j => if (i : ℕ) = j then s i else 0

theorem svdSigma_apply (s : ℕ → ℝ) (i : Fin m) (j : Fin n) :
    svdSigma m n s i j = if (i : ℕ) = j then s i else 0 := rfl

theorem svdSigma_transpose (s : ℕ → ℝ) : (svdSigma m n s)ᵀ = svdSigma n m s := by
  ext i j
  simp only [transpose_apply, svdSigma_apply]
  by_cases h : (j : ℕ) = i
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem svdSigma_congr {s t : ℕ → ℝ} (h : ∀ i, i < m → i < n → s i = t i) :
    svdSigma m n s = svdSigma m n t := by
  ext i j
  simp only [svdSigma_apply]
  split_ifs with hij
  · exact h i i.2 (by rw [hij]; exact j.2)
  · rfl

theorem svdSigma_sub (s t : ℕ → ℝ) :
    svdSigma m n s - svdSigma m n t = svdSigma m n (fun i => s i - t i) := by
  ext i j
  simp only [Matrix.sub_apply, svdSigma_apply]
  split_ifs <;> simp

theorem svdSigma_one : svdSigma n n (fun _ => 1) = 1 := by
  ext i j
  simp [svdSigma_apply, Matrix.one_apply, Fin.val_inj]

theorem mul_svdSigma_apply {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) (s : ℕ → ℝ) (i : Fin p)
    (j : Fin n) :
    (M * svdSigma k n s) i j = if h : (j : ℕ) < k then s j * M i ⟨j, h⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · rw [svdSigma_apply, ite_eq_left rfl]
      exact mul_comm _ _
    · intro l _ hl
      rw [svdSigma_apply, ite_eq_right, mul_zero]
      intro e
      exact hl (Fin.ext e)
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · refine Finset.sum_eq_zero fun l _ => ?_
    rw [svdSigma_apply, ite_eq_right, mul_zero]
    intro e
    exact h (by rw [← e]; exact l.2)

theorem svdSigma_mulVec_apply (s : ℕ → ℝ) (y : Vec n) (i : Fin m) :
    (svdSigma m n s *ᵥ y) i = if h : (i : ℕ) < n then s i * y ⟨i, h⟩ else 0 := by
  simp only [mulVec, dotProduct, svdSigma_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · rw [ite_eq_left rfl]
    · intro l _ hl
      rw [ite_eq_right, zero_mul]
      intro e
      exact hl (Fin.ext e.symm)
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · refine Finset.sum_eq_zero fun l _ => ?_
    rw [ite_eq_right, zero_mul]
    intro e
    exact h (by rw [e]; exact l.2)

theorem svdSigma_mul_svdSigma {k : ℕ} (s t : ℕ → ℝ) :
    svdSigma m k s * svdSigma k n t =
      svdSigma m n (fun i => if i < k then s i * t i else 0) := by
  ext i j
  simp only [mul_svdSigma_apply, svdSigma_apply]
  split_ifs <;> simp_all [mul_comm]
  omega

/-- A sum over `Fin m` of terms that vanish from index `n` on is a sum over `range (min m n)`. -/
theorem svd_sum_fin_ite (F : ℕ → ℝ) :
    ∑ i : Fin m, (if (i : ℕ) < n then F i else 0) = ∑ l ∈ range (min m n), F l := by
  refine (Fin.sum_univ_eq_sum_range (fun l => if l < n then F l else 0) m).trans ?_
  change ∑ l ∈ range m, (if l < n then F l else 0) = _
  rw [← Finset.sum_filter]
  congr 1
  ext l
  simp [lt_min_iff]

/-- Terms from index `a` on that vanish can be dropped from a sum over `range b`. -/
theorem svd_sum_range_of_zero {β : Type*} [AddCommMonoid β] (f : ℕ → β) {a b : ℕ}
    (hab : a ≤ b) (h : ∀ i, a ≤ i → i < b → f i = 0) :
    ∑ i ∈ range b, f i = ∑ i ∈ range a, f i :=
  (Finset.sum_subset (Finset.range_mono hab) fun i hb ha =>
    h i (by simpa using ha) (by simpa using hb)).symm

theorem length_svdSigma_mulVec_sq (t : ℕ → ℝ) (y : Vec n) :
    length (svdSigma m n t *ᵥ y) ^ 2 =
      ∑ j : Fin n, (if (j : ℕ) < m then t j ^ 2 else 0) * y j ^ 2 := by
  let F : ℕ → ℝ := fun l => if h : l < n then t l ^ 2 * y ⟨l, h⟩ ^ 2 else 0
  have h1 : ∀ i : Fin m, (svdSigma m n t *ᵥ y) i * (svdSigma m n t *ᵥ y) i =
      if (i : ℕ) < n then F i else 0 := by
    intro i
    rw [svdSigma_mulVec_apply]
    by_cases h : (i : ℕ) < n
    · simp only [dite_eq_left h, ite_eq_left h, F]
      ring
    · simp only [dite_eq_right h, ite_eq_right h, mul_zero]
  have h2 : ∀ j : Fin n, (if (j : ℕ) < m then t j ^ 2 else 0) * y j ^ 2 =
      if (j : ℕ) < m then F j else 0 := by
    intro j
    by_cases h : (j : ℕ) < m
    · simp only [ite_eq_left h, F, dite_eq_left j.2, Fin.eta]
    · simp only [ite_eq_right h, zero_mul]
  rw [length_sq, dotProduct_eq_sum, Fintype.sum_congr _ _ h1, Fintype.sum_congr _ _ h2,
    svd_sum_fin_ite F, svd_sum_fin_ite F, min_comm]

theorem length_svdSigma_mulVec_le {t : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ i, i < m → i < n → |t i| ≤ c) (y : Vec n) :
    length (svdSigma m n t *ᵥ y) ≤ c * length y := by
  rw [← pow_le_pow_iff_left₀ (length_nonneg _) (mul_nonneg hc (length_nonneg y)) two_ne_zero,
    mul_pow, length_svdSigma_mulVec_sq, length_sq, dotProduct_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h
  · have : t j ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (ht j h j.2) 2
    nlinarith [mul_self_nonneg (y j)]
  · rw [zero_mul]
    exact mul_nonneg (sq_nonneg c) (mul_self_nonneg _)

theorem le_length_svdSigma_mulVec {k : ℕ} {t : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ i, i < k → i < m ∧ c ≤ |t i|) (y : Vec k) :
    c * length y ≤ length (svdSigma m k t *ᵥ y) := by
  rw [← pow_le_pow_iff_left₀ (mul_nonneg hc (length_nonneg y)) (length_nonneg _) two_ne_zero,
    mul_pow, length_svdSigma_mulVec_sq, length_sq, dotProduct_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨hjm, hcj⟩ := ht j j.2
  rw [ite_eq_left hjm]
  have : c ^ 2 ≤ t j ^ 2 := by
    rw [← sq_abs (t j)]
    exact pow_le_pow_left₀ hc hcj 2
  nlinarith [mul_self_nonneg (y j)]

theorem svd_length_single (j : Fin n) : length (Pi.single j (1 : ℝ) : Vec n) = 1 := by
  unfold length
  rw [dotProduct_single, Pi.single_eq_same, mul_one, Real.sqrt_one]

theorem length_svdSigma_mulVec_single (t : ℕ → ℝ) (j : Fin n) (hj : (j : ℕ) < m) :
    length (svdSigma m n t *ᵥ (Pi.single j (1 : ℝ) : Vec n)) = |t j| := by
  rw [← pow_left_inj₀ (length_nonneg _) (abs_nonneg _) two_ne_zero, length_svdSigma_mulVec_sq,
    sq_abs, Finset.sum_eq_single j]
  · rw [ite_eq_left hj, Pi.single_eq_same]
    ring
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl]
    ring
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem rank_svdSigma_le {k : ℕ} (t : ℕ → ℝ) (ht : ∀ i, k ≤ i → t i = 0) :
    (svdSigma m n t).rank ≤ k := by
  have h : svdSigma m n t = svdSigma m k (fun _ => 1) * svdSigma k n t := by
    rw [svdSigma_mul_svdSigma]
    congr 1
    funext i
    split_ifs with hi
    · rw [one_mul]
    · exact ht i (not_lt.mp hi)
  rw [h]
  exact (rank_mul_le_left _ _).trans (rank_le_width _)

/-! ### Orthogonal matrices -/

theorem svd_length_orth {Q : Mat n n} (hQ : IsOrthogonalMatrix Q) (x : Vec n) :
    length (Q *ᵥ x) = length x := by
  have h := (orthogonal_matrix Q).out 1 3
  exact h.mp hQ x

theorem svd_orth_mul_transpose {Q : Mat n n} (hQ : IsOrthogonalMatrix Q) : Q * Qᵀ = 1 := by
  have h := (orthogonal_matrix Q).out 1 2
  exact (h.mp hQ).1

theorem svd_orth_transpose {Q : Mat n n} (hQ : IsOrthogonalMatrix Q) :
    IsOrthogonalMatrix Qᵀ := by
  unfold IsOrthogonalMatrix
  rw [transpose_transpose]
  exact svd_orth_mul_transpose hQ

theorem svd_length_col {Q : Mat n n} (hQ : IsOrthogonalMatrix Q) (j : Fin n) :
    length (Q.col j) = 1 := by
  have hQ' : Qᵀ * Q = 1 := hQ
  unfold length
  rw [col_dotProduct_col, hQ', one_apply_eq, Real.sqrt_one]

/-- The matrix whose columns are the vectors of an orthonormal basis is orthogonal. -/
theorem svd_orth_of_basis (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    IsOrthogonalMatrix (Matrix.of fun i j => WithLp.ofLp (b j) i) := by
  unfold IsOrthogonalMatrix
  ext j k
  rw [← col_dotProduct_col, Matrix.one_apply]
  have h : (Matrix.of fun i j => WithLp.ofLp (b j) i).col j ⬝ᵥ
      (Matrix.of fun i j => WithLp.ofLp (b j) i).col k = inner ℝ (b j) (b k) := by
    rw [← inner_toEuclidean]
    rfl
  rw [h, orthonormal_iff_ite.mp b.orthonormal j k]

theorem svd_linIndep_col {Q : Mat n n} (hQ : IsOrthogonalMatrix Q) (p : Fin n → Prop) :
    LinearIndependent ℝ (fun j : {j // p j} => Q.col j) := by
  have h := (orthogonal_matrix Q).out 1 2
  exact (linearIndependent_col_iff_isUnit.mpr (h.mp hQ).2.1).comp
    Subtype.val Subtype.val_injective

theorem svd_mul_mid {p q k l o : ℕ} {V : Mat k k} (hV : Vᵀ * V = 1)
    (X : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin q) (Fin k) ℝ)
    (Q : Matrix (Fin k) (Fin l) ℝ) (Y : Matrix (Fin l) (Fin o) ℝ) :
    X * P * Vᵀ * (V * Q * Y) = X * (P * Q) * Y := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᵀ V (Q * Y), hV, Matrix.one_mul]

/-- The column `i` of `M`, or `0` when `i` is past the last column. -/
def svdCol {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (i : ℕ) : Vec p :=
  if h : i < q then M.col ⟨i, h⟩ else 0

theorem svdCol_fin {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (j : Fin q) :
    svdCol M j = M.col j := by
  rw [svdCol, dite_eq_left j.2]

/-! ### The spectral norm and the Frobenius norm -/

/-- The matrix `A` as a continuous linear map between Euclidean spaces. -/
noncomputable abbrev svdCLM (A : Mat m n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (toEuclideanLin.trans LinearMap.toContinuousLinearMap) A

theorem svdCLM_toEuclidean (A : Mat m n) (x : Vec n) :
    svdCLM A (toEuclidean x) = toEuclidean (A *ᵥ x) := rfl

/-- The spectral norm of a real `m × n` matrix `A` is
`‖A‖ = max over x ≠ 0 of ‖A x‖ / ‖x‖ = max over ‖x‖ = 1 of ‖A x‖`.

In Lean: the least upper bound of `length (A x)` over the unit vectors `x`. -/
@[book "def:spectral-norm"]
noncomputable def specNorm (A : Mat m n) : ℝ :=
  sSup ((fun x => length (A *ᵥ x)) '' {x | length x = 1})

theorem specNorm_eq_norm_svdCLM (A : Mat m n) : specNorm A = ‖svdCLM A‖ := by
  rw [← ContinuousLinearMap.sSup_sphere_eq_norm, specNorm]
  congr 1
  ext t
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨toEuclidean x, by rw [← length_eq_norm, hx],
      by rw [svdCLM_toEuclidean, length_eq_norm]⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨WithLp.ofLp y, by rw [length_eq_norm]; exact hy, ?_⟩
    rw [length_eq_norm]
    rfl

/-- The spectral norm is the operator norm of Mathlib for matrices acting on Euclidean spaces. -/
theorem specNorm_eq_norm (A : Mat m n) :
    specNorm A = @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A := by
  rw [specNorm_eq_norm_svdCLM, Matrix.l2_opNorm_def]

theorem length_mulVec_le_specNorm (A : Mat m n) (x : Vec n) :
    length (A *ᵥ x) ≤ specNorm A * length x := by
  rw [specNorm_eq_norm_svdCLM, length_eq_norm, length_eq_norm, ← svdCLM_toEuclidean]
  exact (svdCLM A).le_opNorm _

theorem specNorm_nonneg (A : Mat m n) : 0 ≤ specNorm A := by
  rw [specNorm_eq_norm_svdCLM]
  exact norm_nonneg _

theorem specNorm_le_of {A : Mat m n} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, length (A *ᵥ x) ≤ c * length x) : specNorm A ≤ c := by
  rw [specNorm_eq_norm_svdCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun y => ?_
  have hy := h (WithLp.ofLp y)
  rw [length_eq_norm, length_eq_norm] at hy
  exact hy

theorem specNorm_add_le (A B : Mat m n) : specNorm (A + B) ≤ specNorm A + specNorm B := by
  refine specNorm_le_of (add_nonneg (specNorm_nonneg A) (specNorm_nonneg B)) fun x => ?_
  rw [add_mulVec, add_mul]
  exact (triangle_inequality _ _).trans
    (add_le_add (length_mulVec_le_specNorm A x) (length_mulVec_le_specNorm B x))

theorem specNorm_orth_mul {Q : Mat m m} (hQ : IsOrthogonalMatrix Q) (A : Mat m n) :
    specNorm (Q * A) = specNorm A := by
  apply le_antisymm
  · refine specNorm_le_of (specNorm_nonneg A) fun x => ?_
    rw [← mulVec_mulVec x Q A, svd_length_orth hQ]
    exact length_mulVec_le_specNorm A x
  · refine specNorm_le_of (specNorm_nonneg _) fun x => ?_
    rw [← svd_length_orth hQ (A *ᵥ x), mulVec_mulVec]
    exact length_mulVec_le_specNorm _ x

theorem specNorm_mul_orth {Q : Mat n n} (hQ : IsOrthogonalMatrix Q) (A : Mat m n) :
    specNorm (A * Q) = specNorm A := by
  apply le_antisymm
  · refine specNorm_le_of (specNorm_nonneg A) fun x => ?_
    rw [← mulVec_mulVec x A Q, ← svd_length_orth hQ x]
    exact length_mulVec_le_specNorm A _
  · refine specNorm_le_of (specNorm_nonneg _) fun x => ?_
    have hx : x = Q *ᵥ (Qᵀ *ᵥ x) := by
      rw [mulVec_mulVec, svd_orth_mul_transpose hQ, one_mulVec]
    have h := length_mulVec_le_specNorm (A * Q) (Qᵀ *ᵥ x)
    rw [← mulVec_mulVec (Qᵀ *ᵥ x) A Q, ← hx,
      svd_length_orth (svd_orth_transpose hQ)] at h
    exact h

theorem specNorm_svdSigma_le {t : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ i, i < m → i < n → |t i| ≤ c) : specNorm (svdSigma m n t) ≤ c :=
  specNorm_le_of hc (length_svdSigma_mulVec_le hc ht)

theorem abs_le_specNorm_svdSigma (t : ℕ → ℝ) (j : ℕ) (hm : j < m) (hn : j < n) :
    |t j| ≤ specNorm (svdSigma m n t) := by
  have h := length_mulVec_le_specNorm (svdSigma m n t) (Pi.single (⟨j, hn⟩ : Fin n) 1)
  rwa [length_svdSigma_mulVec_single _ _ hm, svd_length_single, mul_one] at h

/-- The Frobenius norm of a real `m × n` matrix `A` is
`‖A‖_F = (∑ over i, j of a_ij²)^(1/2) = √(tr(AᵀA))`. -/
@[book "def:frobenius-norm"]
noncomputable def frobNorm (A : Mat m n) : ℝ :=
  √(∑ i, ∑ j, A i j ^ 2)

theorem svd_trace_transpose_mul_self (A : Mat m n) :
    trace (Aᵀ * A) = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]
  simp only [sq]

theorem frobNorm_eq_sqrt_trace (A : Mat m n) : frobNorm A = √(trace (Aᵀ * A)) := by
  rw [frobNorm, svd_trace_transpose_mul_self]

/-- The Frobenius norm is the Frobenius norm of Mathlib. -/
theorem frobNorm_eq_norm (A : Mat m n) :
    frobNorm A = @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm A := by
  rw [Matrix.frobenius_norm_def, frobNorm, Real.sqrt_eq_rpow]
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]

theorem frobNorm_orth_mul {Q : Mat m m} (hQ : IsOrthogonalMatrix Q) (A : Mat m n) :
    frobNorm (Q * A) = frobNorm A := by
  have hQ' : Qᵀ * Q = 1 := hQ
  rw [frobNorm_eq_sqrt_trace, frobNorm_eq_sqrt_trace, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Qᵀ Q A, hQ', Matrix.one_mul]

theorem frobNorm_mul_orth {Q : Mat n n} (hQ : IsOrthogonalMatrix Q) (A : Mat m n) :
    frobNorm (A * Q) = frobNorm A := by
  have h : (A * Q)ᵀ * (A * Q) = Qᵀ * (Aᵀ * A * Q) := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [frobNorm_eq_sqrt_trace, frobNorm_eq_sqrt_trace, h, trace_mul_comm,
    Matrix.mul_assoc, svd_orth_mul_transpose hQ, Matrix.mul_one]

theorem frobNorm_svdSigma (t : ℕ → ℝ) :
    frobNorm (svdSigma m n t) = √(∑ i ∈ range (min m n), t i ^ 2) := by
  have h : ∀ i : Fin m, ∑ j : Fin n, svdSigma m n t i j ^ 2 =
      if (i : ℕ) < n then t i ^ 2 else 0 := by
    intro i
    simp only [svdSigma_apply]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i, h⟩]
      · rw [ite_eq_left rfl]
      · intro j _ hj
        rw [ite_eq_right (fun e => hj (Fin.ext e.symm))]
        ring
      · intro hn
        exact absurd (Finset.mem_univ _) hn
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [ite_eq_right (fun e => h (by rw [e]; exact j.2))]
      ring
  rw [frobNorm, Fintype.sum_congr _ _ h, svd_sum_fin_ite (fun i => t i ^ 2)]

/-! ### Singular values -/

theorem svd_gram_eq (A : Mat m n) :
    toEuclideanLin (Aᵀ * A) = LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A := by
  rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  exact toLpLin_mul_same (p := 2) Aᵀ A

theorem svd_isSymmetric_gram (A : Mat m n) : (toEuclideanLin (Aᵀ * A)).IsSymmetric := by
  rw [svd_gram_eq]
  exact (toEuclideanLin A).isSymmetric_adjoint_comp_self

theorem svd_finrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n :=
  finrank_euclideanSpace_fin

/-- The eigenvalues `λ₀ ≥ λ₁ ≥ ⋯ ≥ λ_{n-1}` of `AᵀA`, in decreasing order. -/
noncomputable def svdGramEig (A : Mat m n) : Fin n → ℝ :=
  (svd_isSymmetric_gram A).eigenvalues svd_finrank

/-- Let `A` be a real `m × n` matrix, let `p = min(m, n)`, and let `λ₁ ≥ ⋯ ≥ λₙ ≥ 0` be the
eigenvalues of `AᵀA`. The singular values of `A` are the `p` numbers `σᵢ = √λᵢ`, `i = 1, …, p`,
in the order `σ₁ ≥ σ₂ ≥ ⋯ ≥ σ_p ≥ 0`.

In Lean: the index starts at `0`, so `svdValue A k` is `σ_{k+1}` of the book, and
`svdValue A k = 0` for `k ≥ p`. -/
@[book "def:singular-value"]
noncomputable def svdValue (A : Mat m n) (k : ℕ) : ℝ :=
  if h : k < min m n then √(svdGramEig A ⟨k, (lt_min_iff.mp h).2⟩) else 0

theorem svd_eigenvalues_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T S : E →ₗ[ℝ] E} (h : T = S) (hT : T.IsSymmetric)
    (hS : S.IsSymmetric) {k : ℕ} (hk : Module.finrank ℝ E = k) :
    hT.eigenvalues hk = hS.eigenvalues hk := by
  subst h
  rfl

theorem svdGramEig_eq (A : Mat m n) (i : Fin n) :
    svdGramEig A i = (toEuclideanLin A).singularValues i ^ 2 := by
  rw [(toEuclideanLin A).sq_singularValues_fin svd_finrank i]
  unfold svdGramEig
  exact congrFun (svd_eigenvalues_congr (svd_gram_eq A) _ _ svd_finrank) i

theorem svd_rank_eq_finrank_range (A : Mat m n) :
    A.rank = Module.finrank ℝ (LinearMap.range (toEuclideanLin A)) := by
  rw [Matrix.rank_eq_finrank_range_toLin A (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis, ← toEuclideanLin_eq_toLin_orthonormal]

/-- The singular values are those of Mathlib, for `A` as a linear map of Euclidean spaces. -/
theorem svdValue_eq_singularValues (A : Mat m n) (k : ℕ) :
    svdValue A k = (toEuclideanLin A).singularValues k := by
  unfold svdValue
  split_ifs with h
  · rw [svdGramEig_eq, Real.sqrt_sq (LinearMap.singularValues_nonneg _ _)]
  · symm
    by_cases hn : n ≤ k
    · exact LinearMap.singularValues_of_finrank_le _
        (by rw [finrank_euclideanSpace_fin]; exact hn)
    · have hm : m ≤ k := by
        by_contra hm
        exact h (lt_min (by omega) (by omega))
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
      exact (Submodule.finrank_le _).trans (by rw [finrank_euclideanSpace_fin]; exact hm)

theorem svdValue_nonneg (A : Mat m n) (k : ℕ) : 0 ≤ svdValue A k := by
  rw [svdValue_eq_singularValues]
  exact LinearMap.singularValues_nonneg _ _

theorem svdValue_antitone (A : Mat m n) : Antitone (svdValue A) := by
  intro a b h
  rw [svdValue_eq_singularValues, svdValue_eq_singularValues]
  exact LinearMap.singularValues_antitone _ h

theorem svdValue_pos_iff (A : Mat m n) (k : ℕ) : 0 < svdValue A k ↔ k < A.rank := by
  rw [svdValue_eq_singularValues, svd_rank_eq_finrank_range]
  exact LinearMap.singularValues_pos_iff_lt_finrank_range _

theorem svdValue_eq_zero_iff (A : Mat m n) (k : ℕ) : svdValue A k = 0 ↔ A.rank ≤ k := by
  rw [svdValue_eq_singularValues, svd_rank_eq_finrank_range]
  exact LinearMap.singularValues_eq_zero_iff_le_finrank_range _

theorem svd_rank_le_min (A : Mat m n) : A.rank ≤ min m n :=
  le_min (rank_le_height A) (rank_le_width A)

/-- An orthonormal basis of eigenvectors of `AᵀA`, sorted like the singular values: the images
`A vᵢ` are orthogonal, with `‖A vᵢ‖² = σᵢ²`. -/
theorem svd_exists_eigvec (A : Mat m n) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), ∀ i j,
      (A *ᵥ WithLp.ofLp (b i)) ⬝ᵥ (A *ᵥ WithLp.ofLp (b j)) =
        if i = j then svdValue A i ^ 2 else 0 := by
  refine ⟨(toEuclideanLin A).isSymmetric_adjoint_comp_self.eigenvectorBasis
    svd_finrank, fun i j => ?_⟩
  rw [← inner_toEuclidean]
  change inner ℝ (toEuclideanLin A _) (toEuclideanLin A _) = _
  rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
    LinearMap.IsSymmetric.apply_eigenvectorBasis, inner_smul_right,
    orthonormal_iff_ite.mp (OrthonormalBasis.orthonormal _) i j]
  have he : (toEuclideanLin A).isSymmetric_adjoint_comp_self.eigenvalues svd_finrank j =
      svdValue A j ^ 2 := by
    rw [svdValue_eq_singularValues]
    exact ((toEuclideanLin A).sq_singularValues_fin svd_finrank j).symm
  split_ifs with h
  · subst h
    rw [mul_one]
    exact he
  · rw [mul_zero]

/-! ### The singular value decomposition -/

/-- Let `A` be a real `m × n` matrix and `σ > 0` a singular value of `A`. Unit vectors `v` in
`ℝⁿ` and `u` in `ℝᵐ` with `A v = σ u` and `Aᵀ u = σ v` are a right singular vector and a left
singular vector of `A` for `σ`. -/
@[book "def:singular-vectors"]
def IsSingularPair (A : Mat m n) (σ : ℝ) (v : Vec n) (u : Vec m) : Prop :=
  0 < σ ∧ length v = 1 ∧ length u = 1 ∧ A *ᵥ v = σ • u ∧ Aᵀ *ᵥ u = σ • v

/-- The factorization `A = U Σ Vᵀ` of `thm:svd` is a singular value decomposition (SVD) of `A`:
`U` and `V` are orthogonal of orders `m` and `n`, and `Σ` is `m × n` with
`σ₁ ≥ ⋯ ≥ σ_r > 0` in the first `r` diagonal places and zeros elsewhere. Keeping only the first
`r` columns gives the reduced SVD `A = U_r Σ_r V_rᵀ = σ₁ u₁ v₁ᵀ + ⋯ + σ_r u_r v_rᵀ`.

In Lean: `s` lists the diagonal of `Σ` (indices from `0`), and `IsSVD.eq_sum` is the reduced
form. -/
@[book "def:svd"]
def IsSVD (A : Mat m n) (U : Mat m m) (s : ℕ → ℝ) (V : Mat n n) (r : ℕ) : Prop :=
  IsOrthogonalMatrix U ∧ IsOrthogonalMatrix V ∧ r ≤ min m n ∧ Antitone s ∧
    (∀ i, i < r → 0 < s i) ∧ (∀ i, r ≤ i → s i = 0) ∧ A = U * svdSigma m n s * Vᵀ

theorem svd_eq_sum (U : Mat m m) (t : ℕ → ℝ) (V : Mat n n) :
    U * svdSigma m n t * Vᵀ = ∑ i ∈ range (min m n), t i • vecMulVec (svdCol U i) (svdCol V i) := by
  ext a c
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ l, F l = t l * svdCol U l a * svdCol V l c :=
    ⟨_, fun _ => rfl⟩
  have h1 : ∀ j : Fin n, (U * svdSigma m n t) a j * Vᵀ j c =
      if (j : ℕ) < m then F j else 0 := by
    intro j
    rw [mul_svdSigma_apply, transpose_apply]
    by_cases h : (j : ℕ) < m
    · rw [dite_eq_left h, ite_eq_left h, hF]
      simp only [svdCol, dite_eq_left h, dite_eq_left j.2, col_apply, Fin.eta]
    · rw [dite_eq_right h, ite_eq_right h, zero_mul]
  rw [Matrix.mul_apply, Fintype.sum_congr _ _ h1, svd_sum_fin_ite F, min_comm, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hF, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_assoc]

section IsSVD

variable {A : Mat m n} {U : Mat m m} {s : ℕ → ℝ} {V : Mat n n} {r : ℕ}

theorem IsSVD.nonneg (h : IsSVD A U s V r) (i : ℕ) : 0 ≤ s i := by
  by_cases hi : i < r
  · exact (h.2.2.2.2.1 i hi).le
  · rw [h.2.2.2.2.2.1 i (not_lt.mp hi)]

/-- The reduced SVD: `A = σ₁ u₁ v₁ᵀ + ⋯ + σ_r u_r v_rᵀ`. -/
theorem IsSVD.eq_sum (h : IsSVD A U s V r) :
    A = ∑ i ∈ range r, s i • vecMulVec (svdCol U i) (svdCol V i) := by
  rw [h.2.2.2.2.2.2, svd_eq_sum]
  exact svd_sum_range_of_zero _ h.2.2.1 fun i hi _ => by rw [h.2.2.2.2.2.1 i hi, zero_smul]

theorem IsSVD.mul_right (h : IsSVD A U s V r) : A * V = U * svdSigma m n s := by
  have hV' : Vᵀ * V = 1 := h.2.1
  rw [h.2.2.2.2.2.2, Matrix.mul_assoc, hV', Matrix.mul_one]

theorem IsSVD.transpose (h : IsSVD A U s V r) : IsSVD Aᵀ V s U r := by
  obtain ⟨hU, hV, hr, hs, hpos, hzero, hA⟩ := h
  refine ⟨hV, hU, by rw [min_comm]; exact hr, hs, hpos, hzero, ?_⟩
  rw [hA, transpose_mul, transpose_mul, transpose_transpose, svdSigma_transpose,
    Matrix.mul_assoc]

theorem IsSVD.mulVec_svdCol (h : IsSVD A U s V r) (i : ℕ) :
    A *ᵥ svdCol V i = s i • svdCol U i := by
  by_cases hi : i < n
  · funext a
    have h1 : (A *ᵥ svdCol V i) a = (A * V) a ⟨i, hi⟩ := by
      simp only [svdCol, dite_eq_left hi, mulVec, dotProduct, Matrix.mul_apply, col_apply]
    rw [h1, h.mul_right, mul_svdSigma_apply, Pi.smul_apply, smul_eq_mul, svdCol]
    split_ifs <;> simp
  · have hz : s i = 0 := h.2.2.2.2.2.1 i (h.2.2.1.trans ((min_le_right m n).trans (not_lt.mp hi)))
    rw [hz, zero_smul, svdCol, dite_eq_right hi, mulVec_zero]

theorem IsSVD.singularPair (h : IsSVD A U s V r) {i : ℕ} (hi : i < r) :
    IsSingularPair A (s i) (svdCol V i) (svdCol U i) := by
  have him : i < m := lt_of_lt_of_le hi (h.2.2.1.trans (min_le_left m n))
  have hin : i < n := lt_of_lt_of_le hi (h.2.2.1.trans (min_le_right m n))
  refine ⟨h.2.2.2.2.1 i hi, ?_, ?_, h.mulVec_svdCol i, h.transpose.mulVec_svdCol i⟩
  · rw [svdCol, dite_eq_left hin]
    exact svd_length_col h.2.1 _
  · rw [svdCol, dite_eq_left him]
    exact svd_length_col h.1 _

/-- The lower bound behind the Eckart-Young theorem: a matrix `B` of rank at most `k` is at
spectral distance at least `σ_{k+1}` from `A`. -/
theorem IsSVD.le_specNorm_sub (h : IsSVD A U s V r) {B : Mat m n} {k : ℕ}
    (hB : B.rank ≤ k) : s k ≤ specNorm (A - B) := by
  have hnn := h.nonneg
  obtain ⟨hU, hV, hr, hs, -, hzero, hA⟩ := h
  by_cases hkr : k < r
  swap
  · rw [hzero k (not_lt.mp hkr)]
    exact specNorm_nonneg _
  have hkn : k + 1 ≤ n := lt_of_lt_of_le hkr (hr.trans (min_le_right m n))
  have hkm : k + 1 ≤ m := lt_of_lt_of_le hkr (hr.trans (min_le_left m n))
  have hV' : Vᵀ * V = 1 := hV
  obtain ⟨E, hE⟩ : ∃ E, E = svdSigma n (k + 1) (fun _ => (1 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨z, hz, hz0⟩ : ∃ z : Vec (k + 1), (B * V * E) *ᵥ z = 0 ∧ z ≠ 0 := by
    have h1 := rank_add_finrank_ker (B * V * E)
    have h2 : (B * V * E).rank ≤ k :=
      ((rank_mul_le_left _ _).trans (rank_mul_le_left _ _)).trans hB
    have hne : LinearMap.ker (B * V * E).mulVecLin ≠ ⊥ := by
      intro hb
      rw [hb, finrank_bot] at h1
      omega
    obtain ⟨z, hzk, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨z, by rwa [LinearMap.mem_ker, mulVecLin_apply] at hzk, hz0⟩
  have hlenE : ∀ w : Vec (k + 1), length (E *ᵥ w) = length w := by
    intro w
    rw [hE]
    apply le_antisymm
    · have h1 := length_svdSigma_mulVec_le (m := n) (t := fun _ => 1) zero_le_one
        (fun i _ _ => by simp) w
      rwa [one_mul] at h1
    · have h1 := le_length_svdSigma_mulVec (m := n) (t := fun _ => 1) zero_le_one
        (fun i hi => ⟨by omega, by simp⟩) w
      rwa [one_mul] at h1
  have hAx : (A - B) *ᵥ (V *ᵥ (E *ᵥ z)) = U *ᵥ ((svdSigma m n s * E) *ᵥ z) := by
    have hBx : B *ᵥ (V *ᵥ (E *ᵥ z)) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec]
      exact hz
    rw [sub_mulVec, hBx, sub_zero, hA, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc (U * svdSigma m n s) Vᵀ V, hV', Matrix.mul_one, Matrix.mul_assoc]
  have hlow : s k * length z ≤ length ((svdSigma m n s * E) *ᵥ z) := by
    rw [hE, svdSigma_mul_svdSigma]
    refine le_length_svdSigma_mulVec (hnn k) (fun i hi => ⟨by omega, ?_⟩) z
    rw [ite_eq_left (by omega : i < n), mul_one, abs_of_nonneg (hnn i)]
    exact hs (by omega : i ≤ k)
  have hzpos : 0 < length z := (length_pos_iff z).mpr hz0
  have hup := length_mulVec_le_specNorm (A - B) (V *ᵥ (E *ᵥ z))
  rw [hAx, svd_length_orth hU, svd_length_orth hV, hlenE] at hup
  exact le_of_mul_le_mul_right (hlow.trans hup) hzpos

end IsSVD

/-- Every real matrix has an SVD, with the singular values on the diagonal and `r = rank A`. -/
theorem svd_exists (A : Mat m n) : ∃ U V, IsSVD A U (svdValue A) V A.rank := by
  obtain ⟨b, hdot⟩ := svd_exists_eigvec A
  have hrm : A.rank ≤ m := rank_le_height A
  have hrn : A.rank ≤ n := rank_le_width A
  obtain ⟨w, hw⟩ : ∃ w : Fin m → EuclideanSpace ℝ (Fin m), ∀ (i : Fin m) (h : (i : ℕ) < n),
      w i = WithLp.toLp 2 ((svdValue A i)⁻¹ • (A *ᵥ WithLp.ofLp (b ⟨i, h⟩))) :=
    ⟨fun i => if h : (i : ℕ) < n then
      WithLp.toLp 2 ((svdValue A i)⁻¹ • (A *ᵥ WithLp.ofLp (b ⟨i, h⟩))) else 0,
      fun i h => dite_eq_left h⟩
  have hon : Orthonormal ℝ ({i : Fin m | (i : ℕ) < A.rank}.domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_ofPred_eq] at hi hj
    have hin : (i : ℕ) < n := lt_of_lt_of_le hi hrn
    have hjn : (j : ℕ) < n := lt_of_lt_of_le hj hrn
    change inner ℝ (w i) (w j) = _
    rw [hw i hin, hw j hjn, inner_toEuclidean, smul_dotProduct, dotProduct_smul, hdot]
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < svdValue A i := (svdValue_pos_iff A i).mpr hi
      rw [ite_eq_left rfl, ite_eq_left rfl, smul_eq_mul, smul_eq_mul]
      field_simp
    · rw [ite_eq_right (by simpa [Fin.ext_iff] using hij), ite_eq_right (by simpa using hij),
        smul_zero, smul_zero]
  obtain ⟨bU, hbU⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin]) hon
  obtain ⟨U, hU, hUdef⟩ : ∃ U : Mat m m, IsOrthogonalMatrix U ∧
      ∀ i j, U i j = WithLp.ofLp (bU j) i := ⟨_, svd_orth_of_basis bU, fun _ _ => rfl⟩
  obtain ⟨V, hV, hVdef⟩ : ∃ V : Mat n n, IsOrthogonalMatrix V ∧
      ∀ i j, V i j = WithLp.ofLp (b j) i := ⟨_, svd_orth_of_basis b, fun _ _ => rfl⟩
  have hAV : A * V = U * svdSigma m n (svdValue A) := by
    ext i j
    rw [mul_svdSigma_apply]
    have hcol : (A * V) i j = (A *ᵥ WithLp.ofLp (b j)) i := by
      rw [Matrix.mul_apply]
      simp only [mulVec, dotProduct, hVdef]
    rw [hcol]
    by_cases hjr : (j : ℕ) < A.rank
    · have hjm : (j : ℕ) < m := lt_of_lt_of_le hjr hrm
      have hpos : 0 < svdValue A j := (svdValue_pos_iff A j).mpr hjr
      rw [dite_eq_left hjm, hUdef, hbU ⟨j, hjm⟩ hjr, hw ⟨j, hjm⟩ j.2]
      simp only [Fin.eta, Pi.smul_apply, smul_eq_mul]
      field_simp
    · have hz : svdValue A j = 0 := (svdValue_eq_zero_iff A j).mpr (not_lt.mp hjr)
      have h0 : A *ᵥ WithLp.ofLp (b j) = 0 := by
        apply dotProduct_self_eq_zero.mp
        rw [hdot j j, ite_eq_left rfl, hz]
        ring
      rw [h0, Pi.zero_apply]
      split_ifs <;> simp [hz]
  refine ⟨U, V, hU, hV, svd_rank_le_min A, svdValue_antitone A,
    fun i hi => (svdValue_pos_iff A i).mpr hi,
    fun i hi => (svdValue_eq_zero_iff A i).mpr hi, ?_⟩
  calc A = A * (V * Vᵀ) := by rw [svd_orth_mul_transpose hV, Matrix.mul_one]
    _ = U * svdSigma m n (svdValue A) * Vᵀ := by rw [← Matrix.mul_assoc, hAV]

/-! ### Truncation and uniqueness -/

/-- The truncated sum `A_k = σ₁ u₁ v₁ᵀ + ⋯ + σ_k u_k v_kᵀ` of the first `k` terms of an SVD. -/
noncomputable def svdTrunc (U : Mat m m) (s : ℕ → ℝ) (V : Mat n n) (k : ℕ) : Mat m n :=
  ∑ i ∈ range k, s i • vecMulVec (svdCol U i) (svdCol V i)

section IsSVD

variable {A : Mat m n} {U : Mat m m} {s : ℕ → ℝ} {V : Mat n n} {r : ℕ}

theorem IsSVD.svdTrunc_eq (h : IsSVD A U s V r) (k : ℕ) :
    svdTrunc U s V k = U * svdSigma m n (fun i => if i < k then s i else 0) * Vᵀ := by
  rw [svd_eq_sum, svdTrunc]
  have hc1 : min k (min m n) ≤ k := min_le_left _ _
  have hc2 : min k (min m n) ≤ min m n := min_le_right _ _
  rw [svd_sum_range_of_zero _ hc1, svd_sum_range_of_zero _ hc2]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left (lt_of_lt_of_le (Finset.mem_range.mp hi) hc1)]
  · intro i hi _
    rw [ite_eq_right (by omega), zero_smul]
  · intro i hi _
    have hmin : min m n ≤ i := by omega
    rw [h.2.2.2.2.2.1 i (h.2.2.1.trans hmin), zero_smul]

theorem IsSVD.sub_svdTrunc (h : IsSVD A U s V r) (k : ℕ) :
    A - svdTrunc U s V k = U * svdSigma m n (fun i => if i < k then 0 else s i) * Vᵀ := by
  rw [h.svdTrunc_eq k]
  nth_rewrite 1 [h.2.2.2.2.2.2]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, svdSigma_sub]
  congr 3
  funext i
  split_ifs <;> ring

theorem IsSVD.rank_svdTrunc_le (h : IsSVD A U s V r) (k : ℕ) : (svdTrunc U s V k).rank ≤ k := by
  rw [h.svdTrunc_eq]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
    (rank_svdSigma_le _ fun i hi => ite_eq_right (not_lt.mpr hi)))

theorem IsSVD.specNorm_sub_svdTrunc (h : IsSVD A U s V r) (k : ℕ) :
    specNorm (A - svdTrunc U s V k) = s k := by
  apply le_antisymm _ (h.le_specNorm_sub (h.rank_svdTrunc_le k))
  rw [h.sub_svdTrunc k, specNorm_mul_orth (svd_orth_transpose h.2.1), specNorm_orth_mul h.1]
  refine specNorm_svdSigma_le (h.nonneg k) fun i _ _ => ?_
  split_ifs with hik
  · rw [abs_zero]
    exact h.nonneg k
  · rw [abs_of_nonneg (h.nonneg i)]
    exact h.2.2.2.1 (not_lt.mp hik)

/-- The diagonal of any SVD of `A` holds the singular values of `A`. -/
theorem IsSVD.svdValue_eq (h : IsSVD A U s V r) (k : ℕ) : svdValue A k = s k := by
  obtain ⟨U', V', h'⟩ := svd_exists A
  apply le_antisymm
  · exact (h'.le_specNorm_sub (h.rank_svdTrunc_le k)).trans (h.specNorm_sub_svdTrunc k).le
  · exact (h.le_specNorm_sub (h'.rank_svdTrunc_le k)).trans (h'.specNorm_sub_svdTrunc k).le

/-- The number of nonzero diagonal entries of any SVD of `A` is the rank of `A`. -/
theorem IsSVD.rank_eq (h : IsSVD A U s V r) : r = A.rank := by
  have hk : ∀ k, k < r ↔ k < A.rank := fun k => by
    rw [← svdValue_pos_iff, h.svdValue_eq]
    exact ⟨h.2.2.2.2.1 k, fun hp => by_contra fun hn => hp.ne' (h.2.2.2.2.2.1 k (not_lt.mp hn))⟩
  exact le_antisymm (not_lt.mp fun hlt => lt_irrefl _ ((hk _).mp hlt))
    (not_lt.mp fun hlt => lt_irrefl _ ((hk _).mpr hlt))

end IsSVD

/-- Let `A` be a real `m × n` matrix of rank `r`. There are an orthogonal `m × m` matrix `U`, an
orthogonal `n × n` matrix `V`, and numbers `σ₁ ≥ ⋯ ≥ σ_r > 0` such that `A = U Σ Vᵀ`, where `Σ`
is the `m × n` matrix with `σ₁, …, σ_r` in the first `r` diagonal places and zeros elsewhere.
The `σᵢ` are the positive singular values of `A`, the columns `v₁, …, v_r` of `V` and
`u₁, …, u_r` of `U` are right and left singular vectors, and `A vᵢ = 0` for `i > r`.

In Lean: the first part gives an SVD with the singular values of `A` on the diagonal; the second
part says that every SVD has `r = rank A` and these values on the diagonal. -/
@[book "thm:svd"]
theorem svd (A : Mat m n) :
    (∃ U V, IsSVD A U (svdValue A) V A.rank ∧
      (∀ i, i < A.rank → IsSingularPair A (svdValue A i) (svdCol V i) (svdCol U i)) ∧
      ∀ j : Fin n, A.rank ≤ j → A *ᵥ V.col j = 0) ∧
    ∀ U s V r, IsSVD A U s V r → r = A.rank ∧ ∀ i, s i = svdValue A i := by
  refine ⟨?_, fun U s V r h => ⟨h.rank_eq, fun i => (h.svdValue_eq i).symm⟩⟩
  obtain ⟨U, V, h⟩ := svd_exists A
  refine ⟨U, V, h, fun i hi => h.singularPair hi, fun j hj => ?_⟩
  have := h.mulVec_svdCol j
  rwa [(svdValue_eq_zero_iff A j).mpr hj, zero_smul, svdCol_fin] at this

/-! ### Reading the SVD -/

theorem svd_card_lt {r : ℕ} (hr : r ≤ n) : Fintype.card {j : Fin n // (j : ℕ) < r} = r :=
  (Fintype.card_congr ⟨fun j => ⟨j.1, j.2⟩, fun i => ⟨⟨i, lt_of_lt_of_le i.2 hr⟩, i.2⟩,
    fun _ => rfl, fun _ => rfl⟩).trans (Fintype.card_fin r)

theorem svd_card_ge {r : ℕ} (hr : r ≤ n) : Fintype.card {j : Fin n // r ≤ (j : ℕ)} = n - r := by
  have h1 := Fintype.card_subtype_compl (fun j : Fin n => (j : ℕ) < r)
  rw [Fintype.card_fin, svd_card_lt hr] at h1
  rw [← h1]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => not_lt.symm)

theorem svd_leftNullSpace_eq (A : Mat m n) : leftNullSpace A = nullSpace Aᵀ := by
  ext y
  rw [mem_leftNullSpace_iff, mem_nullSpace_iff, mulVec_transpose]

section IsSVD

variable {A : Mat m n} {U : Mat m m} {s : ℕ → ℝ} {V : Mat n n} {r : ℕ}

theorem IsSVD.span_nullSpace (h : IsSVD A U s V r) :
    Submodule.span ℝ (Set.range fun j : {j : Fin n // r ≤ (j : ℕ)} => V.col j) =
      nullSpace A := by
  have hrn : r ≤ n := h.2.2.1.trans (min_le_right m n)
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_nullSpace_iff]
    have := h.mulVec_svdCol j
    rwa [h.2.2.2.2.2.1 j j.2, zero_smul, svdCol_fin] at this
  · rw [finrank_span_eq_card (svd_linIndep_col h.2.1 _), svd_card_ge hrn]
    have := rank_add_finrank_ker A
    rw [← h.rank_eq] at this
    change n - r = Module.finrank ℝ (LinearMap.ker A.mulVecLin)
    omega

theorem IsSVD.span_columnSpace (h : IsSVD A U s V r) :
    Submodule.span ℝ (Set.range fun i : {i : Fin m // (i : ℕ) < r} => U.col i) =
      columnSpace A := by
  have hrm : r ≤ m := h.2.2.1.trans (min_le_left m n)
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, (mem_columnSpace_iff A _).1]
    refine ⟨(s i.1)⁻¹ • svdCol V i.1, ?_⟩
    rw [mulVec_smul, h.mulVec_svdCol, smul_smul, inv_mul_cancel₀ (h.2.2.2.2.1 _ i.2).ne',
      one_smul, svdCol_fin]
  · rw [finrank_span_eq_card (svd_linIndep_col h.1 _), svd_card_lt hrm, (four_subspaces A).2.1,
      h.rank_eq]

end IsSVD

/-- Let `A = U Σ Vᵀ` be an SVD with `r` positive singular values. Then `r = rank A`, and
1. `v₁, …, v_r` is an orthonormal basis of the row space `C(Aᵀ)`;
2. `v_{r+1}, …, vₙ` is an orthonormal basis of the null space `N(A)`;
3. `u₁, …, u_r` is an orthonormal basis of the column space `C(A)`;
4. `u_{r+1}, …, u_m` is an orthonormal basis of the left null space `N(Aᵀ)`.

In Lean: the columns of `U` and `V` are orthonormal since the matrices are orthogonal, and each
group of columns spans the subspace. -/
@[book "thm:svd-rank"]
theorem svd_rank {A : Mat m n} {U : Mat m m} {s : ℕ → ℝ} {V : Mat n n} {r : ℕ}
    (h : IsSVD A U s V r) :
    r = A.rank ∧
      Submodule.span ℝ (Set.range fun j : {j : Fin n // (j : ℕ) < r} => V.col j) =
        rowSpace A ∧
      Submodule.span ℝ (Set.range fun j : {j : Fin n // r ≤ (j : ℕ)} => V.col j) =
        nullSpace A ∧
      Submodule.span ℝ (Set.range fun i : {i : Fin m // (i : ℕ) < r} => U.col i) =
        columnSpace A ∧
      Submodule.span ℝ (Set.range fun i : {i : Fin m // r ≤ (i : ℕ)} => U.col i) =
        leftNullSpace A := by
  refine ⟨h.rank_eq, ?_, h.span_nullSpace, h.span_columnSpace, ?_⟩
  · rw [rowSpace_eq]
    exact h.transpose.span_columnSpace
  · rw [svd_leftNullSpace_eq]
    exact h.transpose.span_nullSpace

/-- Let `A` be an invertible `n × n` matrix with singular values `σ₁ ≥ ⋯ ≥ σₙ > 0`. There are
orthonormal bases `v₁, …, vₙ` and `u₁, …, uₙ` of `ℝⁿ` with `A vᵢ = σᵢ uᵢ`. The image of the
unit sphere under `A` is the ellipsoid `z₁²/σ₁² + ⋯ + zₙ²/σₙ² = 1`, where `zᵢ` are the
coordinates in the basis `u₁, …, uₙ`. Its semi-axes are the vectors `σᵢ uᵢ`.

In Lean: the bases are the columns of orthogonal matrices `V` and `U`, and the coordinate
`zᵢ` of `y` is `uᵢ · y`. -/
@[book "prop:ellipse"]
theorem ellipse {A : Mat n n} (hA : IsUnit A) :
    ∃ U V : Mat n n, IsOrthogonalMatrix U ∧ IsOrthogonalMatrix V ∧
      (∀ i : Fin n, 0 < svdValue A i ∧ A *ᵥ V.col i = svdValue A i • U.col i) ∧
      (fun x => A *ᵥ x) '' {x | length x = 1} =
        {y | ∑ i : Fin n, (U.col i ⬝ᵥ y) ^ 2 / svdValue A i ^ 2 = 1} := by
  obtain ⟨U, V, h⟩ := svd_exists A
  have hrank : A.rank = n := by rw [rank_of_isUnit A hA, Fintype.card_fin]
  have hpos : ∀ i : Fin n, 0 < svdValue A i :=
    fun i => (svdValue_pos_iff A i).mpr (by rw [hrank]; exact i.2)
  have hU' : Uᵀ * U = 1 := h.1
  have hV' : Vᵀ * V = 1 := h.2.1
  have hcoord : ∀ (v : Vec n) (i : Fin n), U.col i ⬝ᵥ (U *ᵥ v) = v i := fun v i => by
    change (Uᵀ *ᵥ (U *ᵥ v)) i = v i
    rw [mulVec_mulVec, hU', one_mulVec]
  have hAx : ∀ x, A *ᵥ x = U *ᵥ (svdSigma n n (svdValue A) *ᵥ (Vᵀ *ᵥ x)) := fun x => by
    conv_lhs => rw [h.2.2.2.2.2.2]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hS : ∀ (w : Vec n) (i : Fin n),
      (svdSigma n n (svdValue A) *ᵥ w) i = svdValue A i * w i := fun w i => by
    simp [svdSigma_mulVec_apply]
  refine ⟨U, V, h.1, h.2.1, fun i => ⟨hpos i, ?_⟩, ?_⟩
  · have := h.mulVec_svdCol i
    rwa [svdCol_fin, svdCol_fin] at this
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hw : length (Vᵀ *ᵥ x) = 1 := by
      rw [svd_length_orth (svd_orth_transpose h.2.1), hx]
    have ht : ∀ i : Fin n, (U.col i ⬝ᵥ (A *ᵥ x)) ^ 2 / svdValue A i ^ 2 =
        (Vᵀ *ᵥ x) i * (Vᵀ *ᵥ x) i := fun i => by
      rw [hAx x, hcoord, hS, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 (hpos i).ne'), sq]
    rw [Fintype.sum_congr _ _ ht, ← dotProduct_eq_sum, ← length_sq, hw, one_pow]
  · intro hy
    refine ⟨V *ᵥ (fun i => (U.col i ⬝ᵥ y) / svdValue A i), ?_, ?_⟩
    · rw [svd_length_orth h.2.1]
      refine (pow_left_inj₀ (length_nonneg _) zero_le_one two_ne_zero).mp ?_
      rw [length_sq, dotProduct_eq_sum, one_pow, ← hy]
      exact Fintype.sum_congr _ _ fun i => by ring
    · have hSw : svdSigma n n (svdValue A) *ᵥ (fun i => (U.col i ⬝ᵥ y) / svdValue A i) =
          Uᵀ *ᵥ y := by
        funext i
        rw [hS]
        change svdValue A i * ((U.col i ⬝ᵥ y) / svdValue A i) = U.col i ⬝ᵥ y
        rw [mul_div_assoc']
        exact mul_div_cancel_left₀ _ (hpos i).ne'
      rw [hAx, mulVec_mulVec _ Vᵀ V, hV', one_mulVec, hSw, mulVec_mulVec,
        svd_orth_mul_transpose h.1, one_mulVec]

/-! ### Norms and singular values -/

/-- For every real `m × n` matrix `A` with singular values `σ₁ ≥ ⋯ ≥ σ_p`, `p = min(m, n)`,
`‖A‖ = σ₁` and `‖A‖_F = √(σ₁² + ⋯ + σ_p²)`. Both norms are unchanged when `A` is multiplied on
the left or on the right by an orthogonal matrix. -/
@[book "thm:norm-sigma"]
theorem norm_sigma (A : Mat m n) :
    specNorm A = svdValue A 0 ∧
      frobNorm A = √(∑ i ∈ range (min m n), svdValue A i ^ 2) ∧
      (∀ Q : Mat m m, IsOrthogonalMatrix Q →
        specNorm (Q * A) = specNorm A ∧ frobNorm (Q * A) = frobNorm A) ∧
      ∀ Q : Mat n n, IsOrthogonalMatrix Q →
        specNorm (A * Q) = specNorm A ∧ frobNorm (A * Q) = frobNorm A := by
  obtain ⟨U, V, h⟩ := svd_exists A
  refine ⟨?_, ?_, fun Q hQ => ⟨specNorm_orth_mul hQ A, frobNorm_orth_mul hQ A⟩,
    fun Q hQ => ⟨specNorm_mul_orth hQ A, frobNorm_mul_orth hQ A⟩⟩
  · have := h.specNorm_sub_svdTrunc 0
    rwa [svdTrunc, Finset.range_zero, Finset.sum_empty, sub_zero] at this
  · calc frobNorm A = frobNorm (U * svdSigma m n (svdValue A) * Vᵀ) :=
          congrArg frobNorm h.2.2.2.2.2.2
      _ = _ := by
        rw [frobNorm_mul_orth (svd_orth_transpose h.2.1), frobNorm_orth_mul h.1,
          frobNorm_svdSigma]

/-- The inverse of an invertible matrix from its SVD: `A⁻¹ = V Σ⁻¹ Uᵀ`. -/
theorem IsSVD.inv_eq {A U V : Mat n n} {s : ℕ → ℝ} (h : IsSVD A U s V n) :
    A⁻¹ = V * svdSigma n n (fun i => (s i)⁻¹) * Uᵀ := by
  obtain ⟨hU, hV, -, -, hpos, -, hA⟩ := h
  apply Matrix.inv_eq_right_inv
  have hV' : Vᵀ * V = 1 := hV
  have hS : svdSigma n n s * svdSigma n n (fun i => (s i)⁻¹) = 1 := by
    rw [svdSigma_mul_svdSigma, ← svdSigma_one]
    exact svdSigma_congr fun i hi _ => by rw [ite_eq_left hi, mul_inv_cancel₀ (hpos i hi).ne']
  rw [hA, svd_mul_mid hV', hS, Matrix.mul_one, svd_orth_mul_transpose hU]

theorem specNorm_inv_eq {A : Mat n n} (hA : IsUnit A) :
    specNorm A⁻¹ = (svdValue A (n - 1))⁻¹ := by
  obtain ⟨U, V, h⟩ := svd_exists A
  rw [rank_of_isUnit A hA, Fintype.card_fin] at h
  have hnn := h.nonneg
  rw [h.inv_eq, specNorm_mul_orth (svd_orth_transpose h.1), specNorm_orth_mul h.2.1]
  apply le_antisymm
  · refine specNorm_svdSigma_le (inv_nonneg.mpr (hnn _)) fun i hi _ => ?_
    rw [abs_of_nonneg (inv_nonneg.mpr (hnn i))]
    exact inv_anti₀ (h.2.2.2.2.1 _ (by omega)) (h.2.2.2.1 (by omega : i ≤ n - 1))
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [h.2.2.2.2.2.1 _ (by omega), _root_.inv_zero]
      exact specNorm_nonneg _
    · have := abs_le_specNorm_svdSigma (m := n) (n := n) (fun i => (svdValue A i)⁻¹) (n - 1)
        (by omega) (by omega)
      rwa [abs_of_nonneg (inv_nonneg.mpr (hnn _))] at this

open Classical in
/-- The condition number of an invertible `n × n` matrix `A` is
`κ(A) = ‖A‖ ‖A⁻¹‖ = σ₁ / σₙ`. For a singular square matrix, `κ(A) = ∞`.

In Lean: a value in `EReal`, and `svdCond_eq` gives the formula `σ₁ / σₙ`. -/
@[book "def:condition-number"]
noncomputable def svdCond (A : Mat n n) : EReal :=
  if IsUnit A then ((specNorm A * specNorm A⁻¹ : ℝ) : EReal) else ⊤

theorem svdCond_eq {A : Mat n n} (hA : IsUnit A) :
    svdCond A = ((svdValue A 0 / svdValue A (n - 1) : ℝ) : EReal) := by
  rw [svdCond, ite_eq_left hA, div_eq_mul_inv, (norm_sigma A).1, specNorm_inv_eq hA]

theorem svdCond_of_not_isUnit {A : Mat n n} (hA : ¬ IsUnit A) : svdCond A = ⊤ := by
  rw [svdCond, ite_eq_right hA]

/-! ### The pseudoinverse -/

/-- Let `A = U Σ Vᵀ` be an SVD with positive singular values `σ₁, …, σ_r`. The pseudoinverse of
`A` is the `n × m` matrix `A⁺ = V Σ⁺ Uᵀ = (1/σ₁) v₁ u₁ᵀ + ⋯ + (1/σ_r) v_r u_rᵀ`, where `Σ⁺` is
the `n × m` matrix with `1/σ₁, …, 1/σ_r` on the diagonal and zeros elsewhere.

In Lean: `Σ⁺` has `(s i)⁻¹` on the diagonal, which is `0` when `s i = 0`; `svdPinv_eq_sum` is
the sum form. -/
@[book "def:pseudoinverse"]
noncomputable def svdPinv (U : Mat m m) (s : ℕ → ℝ) (V : Mat n n) : Mat n m :=
  V * svdSigma n m (fun i => (s i)⁻¹) * Uᵀ

theorem svdPinv_eq_sum {A : Mat m n} {U : Mat m m} {s : ℕ → ℝ} {V : Mat n n} {r : ℕ}
    (h : IsSVD A U s V r) :
    svdPinv U s V = ∑ i ∈ range r, (s i)⁻¹ • vecMulVec (svdCol V i) (svdCol U i) := by
  rw [svdPinv, svd_eq_sum, min_comm]
  exact svd_sum_range_of_zero _ h.2.2.1 fun i hi _ => by
    rw [h.2.2.2.2.2.1 i hi, _root_.inv_zero, zero_smul]

theorem svd_rowSpace_dot_nullSpace {A : Mat m n} {p z : Vec n} (hp : p ∈ rowSpace A)
    (hz : z ∈ nullSpace A) : p ⬝ᵥ z = 0 := by
  rw [rowSpace_eq, (mem_columnSpace_iff _ _).1] at hp
  obtain ⟨w, rfl⟩ := hp
  rw [← dot_mulVec_eq, (mem_nullSpace_iff A z).mp hz, dotProduct_zero]

/-- Let `A = U Σ Vᵀ` be an SVD. For every `b` in `ℝᵐ`, the vector `x⁺ = A⁺ b` is a least squares
solution of `A x = b`: it makes `‖A x - b‖` as small as possible. Among all least squares
solutions it is the only one of least length, and the only one in the row space of `A`. -/
@[book "thm:pseudoinverse"]
theorem pseudoinverse {A : Mat m n} {U : Mat m m} {s : ℕ → ℝ} {V : Mat n n} {r : ℕ}
    (h : IsSVD A U s V r) (b : Vec m) :
    IsLeastSquares A b (svdPinv U s V *ᵥ b) ∧
      (∀ x, IsLeastSquares A b x → length (svdPinv U s V *ᵥ b) ≤ length x ∧
        (length x = length (svdPinv U s V *ᵥ b) → x = svdPinv U s V *ᵥ b)) ∧
      svdPinv U s V *ᵥ b ∈ rowSpace A ∧
      ∀ x, IsLeastSquares A b x → x ∈ rowSpace A → x = svdPinv U s V *ᵥ b := by
  have hAt : Aᵀ = V * svdSigma n m s * Uᵀ := h.transpose.2.2.2.2.2.2
  obtain ⟨hU, hV, -, -, -, -, hA⟩ := h
  have hU' : Uᵀ * U = 1 := hU
  have hV' : Vᵀ * V = 1 := hV
  have h1 : Aᵀ * A * svdPinv U s V = Aᵀ := by
    rw [svdPinv, hAt, hA, svd_mul_mid hU', svd_mul_mid hV', svdSigma_mul_svdSigma,
      svdSigma_mul_svdSigma]
    congr 2
    apply svdSigma_congr
    intro i hi hi'
    rw [ite_eq_left hi, ite_eq_left hi', mul_self_mul_inv]
  have h2 : Aᵀ * (U * svdSigma m m (fun i => (s i ^ 2)⁻¹) * Uᵀ) = svdPinv U s V := by
    rw [hAt, svdPinv, svd_mul_mid hU', svdSigma_mul_svdSigma]
    congr 2
    apply svdSigma_congr
    intro i _ hi'
    rw [ite_eq_left hi']
    rcases eq_or_ne (s i) 0 with h0 | h0
    · rw [h0]
      simp
    · rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  have hnormal : (Aᵀ * A) *ᵥ (svdPinv U s V *ᵥ b) = Aᵀ *ᵥ b := by
    rw [mulVec_mulVec, h1]
  have hrow : svdPinv U s V *ᵥ b ∈ rowSpace A := by
    rw [rowSpace_eq, (mem_columnSpace_iff _ _).1]
    exact ⟨(U * svdSigma m m (fun i => (s i ^ 2)⁻¹) * Uᵀ) *ᵥ b, by rw [mulVec_mulVec, h2]⟩
  have hsplit : ∀ x, IsLeastSquares A b x → ∃ z ∈ nullSpace A, x = svdPinv U s V *ᵥ b + z :=
    fun x hx => ((leastSquares_solutions A b).2.1 _ hnormal x).mp hx
  refine ⟨(isLeastSquares_iff_normal A b _).mpr hnormal, fun x hx => ?_, hrow,
    fun x hx hxr => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hsplit x hx
    have hp := pythagoras (svd_rowSpace_dot_nullSpace hrow hz)
    constructor
    · rw [← pow_le_pow_iff_left₀ (length_nonneg _) (length_nonneg _) two_ne_zero, hp]
      nlinarith [sq_nonneg (length z)]
    · intro heq
      rw [heq] at hp
      have hz2 : length z ^ 2 = 0 := by linarith
      rw [(length_rules z 1).2.mp (pow_eq_zero_iff two_ne_zero |>.mp hz2), add_zero]
  · obtain ⟨z, hz, rfl⟩ := hsplit x hx
    have hzr : z ∈ rowSpace A := by
      have := (rowSpace A).sub_mem hxr hrow
      rwa [add_sub_cancel_left] at this
    rw [dotProduct_self_eq_zero.mp (svd_rowSpace_dot_nullSpace hzr hz), add_zero]

/-! ### Low rank approximation -/

/-- Let `X` and `Y` be real `m × n` matrices. For all `i, j ≥ 1`,
`σ_{i+j-1}(X + Y) ≤ σᵢ(X) + σⱼ(Y)`, where `σₖ = 0` when `k` is larger than the number of
singular values.

In Lean: with indices from `0` the inequality reads `σ_{i+j}(X + Y) ≤ σᵢ(X) + σⱼ(Y)`. -/
@[book "lem:weyl-singular"]
theorem weyl_singular (X Y : Mat m n) (i j : ℕ) :
    svdValue (X + Y) (i + j) ≤ svdValue X i + svdValue Y j := by
  obtain ⟨U, V, hX⟩ := svd_exists X
  obtain ⟨U', V', hY⟩ := svd_exists Y
  obtain ⟨U'', V'', hXY⟩ := svd_exists (X + Y)
  have hB : (svdTrunc U (svdValue X) V i + svdTrunc U' (svdValue Y) V' j).rank ≤ i + j :=
    (matrix_rank_add_le _ _).trans (add_le_add (hX.rank_svdTrunc_le i) (hY.rank_svdTrunc_le j))
  calc svdValue (X + Y) (i + j)
      ≤ specNorm (X + Y - (svdTrunc U (svdValue X) V i + svdTrunc U' (svdValue Y) V' j)) :=
        hXY.le_specNorm_sub hB
    _ = specNorm ((X - svdTrunc U (svdValue X) V i) + (Y - svdTrunc U' (svdValue Y) V' j)) := by
        congr 1
        abel
    _ ≤ svdValue X i + svdValue Y j := by
        refine (specNorm_add_le _ _).trans ?_
        rw [hX.specNorm_sub_svdTrunc, hY.specNorm_sub_svdTrunc]

/-- Let `A = σ₁ u₁ v₁ᵀ + ⋯ + σ_r u_r v_rᵀ` be a reduced SVD, let `k < r`, and let
`A_k = σ₁ u₁ v₁ᵀ + ⋯ + σ_k u_k v_kᵀ`. For every matrix `B` of the same size with
`rank B ≤ k`, `‖A - B‖ ≥ ‖A - A_k‖ = σ_{k+1}` and
`‖A - B‖_F ≥ ‖A - A_k‖_F = √(σ_{k+1}² + ⋯ + σ_r²)`.

In Lean: indices start at `0`, so `σ_{k+1}` is `s k` and the Frobenius sum runs over `[k, r)`. -/
@[book "thm:eckart-young"]
theorem eckart_young {A : Mat m n} {U : Mat m m} {s : ℕ → ℝ} {V : Mat n n} {r : ℕ}
    (h : IsSVD A U s V r) {k : ℕ} (hk : k < r) (B : Mat m n) (hB : B.rank ≤ k) :
    specNorm (A - svdTrunc U s V k) = s k ∧ s k ≤ specNorm (A - B) ∧
      frobNorm (A - svdTrunc U s V k) = √(∑ i ∈ Ico k r, s i ^ 2) ∧
      √(∑ i ∈ Ico k r, s i ^ 2) ≤ frobNorm (A - B) := by
  have hrmin := h.2.2.1
  have hIco : ∑ i ∈ range (min m n), (if i < k then 0 else s i) ^ 2 =
      ∑ i ∈ Ico k r, s i ^ 2 := by
    rw [svd_sum_range_of_zero _ hrmin, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) hk.le]
    · rw [Finset.sum_eq_zero fun i hi => by
        rw [ite_eq_left (Finset.mem_Ico.mp hi).2]; ring, zero_add]
      exact Finset.sum_congr rfl fun i hi => by
        rw [ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1)]
    · intro i hi _
      rw [ite_eq_right (by omega), h.2.2.2.2.2.1 i hi]
      ring
  refine ⟨h.specNorm_sub_svdTrunc k, h.le_specNorm_sub hB, ?_, ?_⟩
  · rw [h.sub_svdTrunc, frobNorm_mul_orth (svd_orth_transpose h.2.1), frobNorm_orth_mul h.1,
      frobNorm_svdSigma, hIco]
  · have hweyl : ∀ i, s (i + k) ≤ svdValue (A - B) i := fun i => by
      have hw := weyl_singular (A - B) B i k
      rwa [sub_add_cancel, h.svdValue_eq, (svdValue_eq_zero_iff B k).mpr hB, add_zero] at hw
    rw [(norm_sigma (A - B)).2.1]
    apply Real.sqrt_le_sqrt
    rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ i ∈ range (r - k), s (k + i) ^ 2
        ≤ ∑ i ∈ range (r - k), svdValue (A - B) i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [add_comm]
          exact pow_le_pow_left₀ (h.nonneg _) (hweyl i) 2
      _ ≤ ∑ i ∈ range (min m n), svdValue (A - B) i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun i _ _ => sq_nonneg _

end Math3.A1
