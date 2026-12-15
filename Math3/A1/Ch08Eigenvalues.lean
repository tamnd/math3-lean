/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Topology.Instances.Matrix
import Math3.A1.Ch01Vectors
import Math3.A1.Ch05Dimension
import Math3.A1.Ch06LinearMaps
import Math3.A1.Ch07Determinants

/-!
# A1 Chapter 8: Eigenvalues and eigenvectors

This module states and proves the results of Chapter 8 of the volume A1. A square matrix over a
field `K` is `A : Matrix (Fin n) (Fin n) K`, and vectors are functions `Fin n → K`.

* `IsEigenvector A v` and `IsEigenvalue A c` are the notions of the book. They agree with
  Mathlib's `Module.End.HasEigenvector` and `Module.End.HasEigenvalue` for the map of `A`.
* `charPoly A` is `det (X I - A)`, which equals Mathlib's `Matrix.charpoly`. Its roots are the
  eigenvalues, its coefficients are signed sums of principal minors, and similar matrices share
  it. `traceOf A` is the sum of the diagonal entries.
* `eigenspace A c` is the null space of `A - c I`. Eigenvectors for distinct eigenvalues are
  independent, and so are bases of distinct eigenspaces put together.
* `IsDiagonalizable A` says `A = P D P⁻¹` with `D` diagonal. The criterion: a basis of
  eigenvectors, or eigenspaces whose dimensions add up to `n`. `algMult` and `geomMult` are the
  two multiplicities, and the geometric one is at most the algebraic one.
* Complex eigenvalues: the trace and the determinant are their sum and product, they come in
  conjugate pairs for a real matrix, and a `2 × 2` real matrix has a real form.
* Recurrences `u (k + 1) = A u k` and two-term recurrences, the Rayleigh quotient `eigRayleigh A x`,
  and the convergence of the power method.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Matrix Polynomial Module Finset Filter Topology

namespace Math3.A1

variable {K : Type*} [Field K] {n : ℕ}

/-! ### Eigenvectors and eigenvalues -/

/-- Let `A` be an `n × n` matrix. A vector `v` is an eigenvector of `A` if `v ≠ 0` and there is
a number `λ` with `A v = λ v`. -/
@[book "def:eigenvector"]
def IsEigenvector (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) : Prop :=
  v ≠ 0 ∧ ∃ c : K, A *ᵥ v = c • v

/-- Let `A` be an `n × n` matrix. A number `λ` is an eigenvalue of `A` if there is a vector
`v ≠ 0` with `A v = λ v`. -/
@[book "def:eigenvalue"]
def IsEigenvalue (A : Matrix (Fin n) (Fin n) K) (c : K) : Prop :=
  ∃ v : Fin n → K, v ≠ 0 ∧ A *ᵥ v = c • v

/-- The eigenvectors of the book are Mathlib's eigenvectors of the map `x ↦ A x`. -/
theorem isEigenvector_iff (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    IsEigenvector A v ↔ ∃ c, Module.End.HasEigenvector (toLin' A) c v := by
  simp only [IsEigenvector, Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff,
    toLin'_apply]
  exact ⟨fun ⟨h0, c, hc⟩ => ⟨c, hc, h0⟩, fun ⟨c, hc, h0⟩ => ⟨h0, c, hc⟩⟩

/-- The eigenvalues of the book are Mathlib's eigenvalues of the map `x ↦ A x`. -/
theorem isEigenvalue_iff (A : Matrix (Fin n) (Fin n) K) (c : K) :
    IsEigenvalue A c ↔ Module.End.HasEigenvalue (toLin' A) c := by
  constructor
  · rintro ⟨v, hv, h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨by rwa [Module.End.mem_eigenspace_iff, toLin'_apply], hv⟩)
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    obtain ⟨hm, h0⟩ := Module.End.hasEigenvector_iff.mp hv
    rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hm
    exact ⟨v, h0, hm⟩

/-- `A v = c v` exactly when `(c I - A) v = 0`. -/
theorem smul_one_sub_mulVec_eq_zero_iff (A : Matrix (Fin n) (Fin n) K) (c : K)
    (v : Fin n → K) : (c • (1 : Matrix (Fin n) (Fin n) K) - A) *ᵥ v = 0 ↔ A *ᵥ v = c • v := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]

/-- A square matrix `A` has the eigenvalue 0 exactly when `A` is not invertible. -/
@[book "prop:eig-zero-singular"]
theorem isEigenvalue_zero_iff (A : Matrix (Fin n) (Fin n) K) :
    IsEigenvalue A 0 ↔ ¬IsUnit A := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← exists_mulVec_eq_zero_iff]
  simp [IsEigenvalue]

/-- If `A v = λ v`, then `A^k v = λ^k v` for each `k`. -/
theorem pow_mulVec_of_eigen {A : Matrix (Fin n) (Fin n) K} {v : Fin n → K} {c : K}
    (h : A *ᵥ v = c • v) (k : ℕ) : (A ^ k) *ᵥ v = c ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

/-- Let `A v = λ v` with `v ≠ 0`, and let `c` be a number. Then:
(1) `A^k v = λ^k v` for each `k ≥ 1`;
(2) `(A + c I) v = (λ + c) v`;
(3) if `A` is invertible, then `λ ≠ 0` and `A⁻¹ v = λ⁻¹ v`. -/
@[book "prop:eig-powers"]
theorem eig_powers {A : Matrix (Fin n) (Fin n) K} {v : Fin n → K} {c : K} (hv : v ≠ 0)
    (h : A *ᵥ v = c • v) (d : K) :
    (∀ k : ℕ, 1 ≤ k → (A ^ k) *ᵥ v = c ^ k • v) ∧
      (A + d • (1 : Matrix (Fin n) (Fin n) K)) *ᵥ v = (c + d) • v ∧
      (IsUnit A → c ≠ 0 ∧ A⁻¹ *ᵥ v = c⁻¹ • v) := by
  refine ⟨fun k _ => pow_mulVec_of_eigen h k, ?_, fun hA => ?_⟩
  · rw [add_mulVec, smul_mulVec, one_mulVec, h, add_smul]
  · have hd : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
    have hinv : A⁻¹ *ᵥ (A *ᵥ v) = v := by rw [mulVec_mulVec, nonsing_inv_mul A hd, one_mulVec]
    have hc : c ≠ 0 := by
      rintro rfl
      rw [h, zero_smul, mulVec_zero] at hinv
      exact hv hinv.symm
    refine ⟨hc, ?_⟩
    rw [h, mulVec_smul] at hinv
    calc A⁻¹ *ᵥ v = c⁻¹ • c • A⁻¹ *ᵥ v := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = c⁻¹ • v := by rw [hinv]

/-! ### The characteristic polynomial -/

/-- Let `A` be an `n × n` matrix. The characteristic polynomial of `A` is
`p_A(λ) = det(λ I - A)`. -/
@[book "def:characteristic-polynomial"]
noncomputable def charPoly (A : Matrix (Fin n) (Fin n) K) : K[X] :=
  ((X : K[X]) • (1 : Matrix (Fin n) (Fin n) K[X]) - A.map C).det

/-- The characteristic polynomial of the book is Mathlib's `Matrix.charpoly`. -/
theorem charPoly_eq_charpoly (A : Matrix (Fin n) (Fin n) K) : charPoly A = A.charpoly := by
  rw [charPoly, Matrix.charpoly]
  congr 1
  ext i j
  rw [charmatrix_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Matrix.one_apply_ne h]

/-- The value of `p_A` at `c` is `det(c I - A)`. -/
theorem charPoly_eval (A : Matrix (Fin n) (Fin n) K) (c : K) :
    (charPoly A).eval c = (c • (1 : Matrix (Fin n) (Fin n) K) - A).det := by
  rw [charPoly_eq_charpoly, eval_charpoly, Matrix.scalar_apply, smul_one_eq_diagonal]

theorem charPoly_monic (A : Matrix (Fin n) (Fin n) K) : (charPoly A).Monic := by
  rw [charPoly_eq_charpoly]
  exact charpoly_monic A

/-- Let `A` be an `n × n` matrix and `λ` a number. Then `λ` is an eigenvalue of `A` exactly
when `p_A(λ) = 0`. -/
@[book "thm:eigenvalue-root"]
theorem isEigenvalue_iff_eval_charPoly (A : Matrix (Fin n) (Fin n) K) (c : K) :
    IsEigenvalue A c ↔ (charPoly A).eval c = 0 := by
  rw [charPoly_eval, ← exists_mulVec_eq_zero_iff]
  simp only [smul_one_sub_mulVec_eq_zero_iff, IsEigenvalue]

/-- The trace of an `n × n` matrix `A` is the sum of its diagonal entries,
`tr A = a_11 + a_22 + ... + a_nn`. -/
@[book "def:trace"]
def traceOf (A : Matrix (Fin n) (Fin n) K) : K :=
  ∑ i, A i i

/-- The trace of the book is Mathlib's `Matrix.trace`. -/
theorem traceOf_eq_trace (A : Matrix (Fin n) (Fin n) K) : traceOf A = A.trace :=
  rfl

/-- The sum `s_k` of all principal minors of `A` of size `k`: the determinants of the
submatrices that keep the rows and the columns of a set of `k` indices. -/
def principalMinorSum (A : Matrix (Fin n) (Fin n) K) (k : ℕ) : K :=
  ∑ s ∈ (univ : Finset (Fin n)).powersetCard k,
    (A.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det

/-- Let `A` be an `n × n` matrix. Then
`p_A(λ) = λ^n - s_1 λ^(n-1) + s_2 λ^(n-2) - ... + (-1)^n s_n`, where `s_k` is the sum of all
principal minors of `A` of size `k`. In particular `p_A` has degree `n` and leading coefficient 1,
the coefficient of `λ^(n-1)` is `-tr A`, and the constant term is `p_A(0) = (-1)^n det A`.

In Lean: the part on `λ^(n-1)` assumes `n ≥ 1`. -/
@[book "prop:eig-charpoly-coefficients"]
theorem charPoly_coefficients (A : Matrix (Fin n) (Fin n) K) :
    charPoly A = ∑ k ∈ range (n + 1), C ((-1) ^ k * principalMinorSum A k) * X ^ (n - k) ∧
      (charPoly A).Monic ∧ (charPoly A).natDegree = n ∧
      (1 ≤ n → (charPoly A).coeff (n - 1) = -A.trace) ∧
      (charPoly A).eval 0 = (-1) ^ n * A.det := by
  have hdeg : (charPoly A).natDegree = n := by
    rw [charPoly_eq_charpoly, charpoly_natDegree_eq_dim, Fintype.card_fin]
  refine ⟨?_, charPoly_monic A, hdeg, fun hn => ?_, ?_⟩
  · ext j
    simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases hj : j ≤ n
    · have h := charpoly_coeff_eq_sum_minors A (n - j) (by simp)
      simp only [Fintype.card_fin, Nat.sub_sub_self hj] at h
      rw [charPoly_eq_charpoly, h, Finset.sum_eq_single (n - j)]
      · split_ifs with h' <;> first | omega | rw [principalMinorSum]
      · intro k hk hne
        rw [mem_range] at hk
        split_ifs with h' <;> first | rfl | omega
      · intro hn
        rw [mem_range] at hn
        omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      split_ifs with h' <;> first | rfl | omega
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [charPoly_eq_charpoly, trace_eq_neg_charpoly_coeff, Fintype.card_fin, neg_neg]
  · rw [charPoly_eval, zero_smul, zero_sub, det_neg, Fintype.card_fin]

/-- An `n × n` matrix has at most `n` distinct eigenvalues.

In Lean: each finite set of eigenvalues has at most `n` elements. -/
@[book "cor:eig-at-most-n"]
theorem card_eigenvalues_le (A : Matrix (Fin n) (Fin n) K) (s : Finset K)
    (hs : ∀ c ∈ s, IsEigenvalue A c) : s.card ≤ n := by
  classical
  have hsub : s ⊆ (charPoly A).roots.toFinset := by
    intro c hc
    rw [Multiset.mem_toFinset, mem_roots (charPoly_monic A).ne_zero, IsRoot.def,
      ← isEigenvalue_iff_eval_charPoly]
    exact hs c hc
  calc s.card ≤ (charPoly A).roots.toFinset.card := card_le_card hsub
    _ ≤ Multiset.card (charPoly A).roots := Multiset.toFinset_card_le _
    _ ≤ (charPoly A).natDegree := card_roots' _
    _ = n := (charPoly_coefficients A).2.2.1

/-- The eigenvalues of an upper or lower triangular matrix are its diagonal entries. -/
@[book "prop:eig-triangular"]
theorem isEigenvalue_triangular_iff (A : Matrix (Fin n) (Fin n) K)
    (hA : A.IsUpperTriangular ∨ A.IsLowerTriangular) (c : K) :
    IsEigenvalue A c ↔ ∃ i, A i i = c := by
  have hdiag : ∀ i, (c • (1 : Matrix (Fin n) (Fin n) K) - A) i i = c - A i i := by
    intro i
    simp
  have hdet : (c • (1 : Matrix (Fin n) (Fin n) K) - A).det = ∏ i, (c - A i i) := by
    simp_rw [← hdiag]
    rw [smul_one_eq_diagonal]
    rcases hA with hA | hA
    · exact det_of_isUpperTriangular ((blockTriangular_diagonal _).sub hA)
    · exact det_of_isLowerTriangular _ ((blockTriangular_diagonal _).sub hA)
  rw [isEigenvalue_iff_eval_charPoly, charPoly_eval, hdet, prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- Let `A` be an `n × n` matrix and `P` an invertible `n × n` matrix. Then `P⁻¹ A P` and `A`
have the same characteristic polynomial. So they have the same eigenvalues, the same trace and
the same determinant. -/
@[book "prop:similar-charpoly"]
theorem similar_charPoly (A P : Matrix (Fin n) (Fin n) K) (hP : IsUnit P) :
    charPoly (P⁻¹ * A * P) = charPoly A ∧
      (∀ c, IsEigenvalue (P⁻¹ * A * P) c ↔ IsEigenvalue A c) ∧
      (P⁻¹ * A * P).trace = A.trace ∧ (P⁻¹ * A * P).det = A.det := by
  have hc : charPoly (P⁻¹ * A * P) = charPoly A := by
    rw [charPoly_eq_charpoly, charPoly_eq_charpoly]
    have := charpoly_units_conj' hP.unit A
    rwa [hP.unit_spec] at this
  refine ⟨hc, fun c => ?_, (Similar.trace_rank_eq ⟨P, hP, rfl⟩).1, ?_⟩
  · rw [isEigenvalue_iff_eval_charPoly, isEigenvalue_iff_eval_charPoly, hc]
  · have hd : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
    have h1 := det_nonsing_inv_mul_det P hd
    rw [det_mul, det_mul]
    linear_combination A.det * h1

/-! ### Eigenspaces -/

/-- Let `λ` be an eigenvalue of the `n × n` matrix `A`. The eigenspace of `A` for `λ` is
`E_λ(A) = N(A - λ I) = {v : A v = λ v}`.

In Lean: the eigenspace is defined for each number `λ`; it is `{0}` when `λ` is not an
eigenvalue. -/
@[book "def:eigenspace"]
def eigenspace (A : Matrix (Fin n) (Fin n) K) (c : K) : Submodule K (Fin n → K) :=
  nullSpace (A - c • (1 : Matrix (Fin n) (Fin n) K))

theorem mem_eigenspace_iff (A : Matrix (Fin n) (Fin n) K) (c : K) (v : Fin n → K) :
    v ∈ eigenspace A c ↔ A *ᵥ v = c • v := by
  rw [eigenspace, mem_nullSpace_iff, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

/-- The eigenspace of the book is Mathlib's `Module.End.eigenspace` of the map `x ↦ A x`. -/
theorem eigenspace_eq (A : Matrix (Fin n) (Fin n) K) (c : K) :
    eigenspace A c = Module.End.eigenspace (toLin' A) c := by
  ext v
  rw [mem_eigenspace_iff, Module.End.mem_eigenspace_iff, toLin'_apply]

theorem isEigenvalue_iff_eigenspace_ne_bot (A : Matrix (Fin n) (Fin n) K) (c : K) :
    IsEigenvalue A c ↔ eigenspace A c ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  simp only [mem_eigenspace_iff, IsEigenvalue]
  exact ⟨fun ⟨v, h0, h⟩ => ⟨v, h, h0⟩, fun ⟨v, h, h0⟩ => ⟨v, h0, h⟩⟩

/-- Let `v_1, ..., v_k` be eigenvectors of `A` for the eigenvalues `λ_1, ..., λ_k`, and let
these eigenvalues be distinct. Then `v_1, ..., v_k` are linearly independent. -/
@[book "thm:eigenvectors-independent"]
theorem eigenvectors_independent {k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (v : Fin k → Fin n → K) (c : Fin k → K) (hc : Function.Injective c)
    (hv : ∀ i, v i ≠ 0 ∧ A *ᵥ v i = c i • v i) : LinIndep K v := by
  rw [linIndep_iff]
  refine Module.End.eigenvectors_linearIndependent' (toLin' A) c hc v fun i => ?_
  rw [Module.End.hasEigenvector_iff, ← eigenspace_eq, mem_eigenspace_iff]
  exact ⟨(hv i).2, (hv i).1⟩

/-- Vectors of eigenspaces for distinct numbers that add up to `0` are all `0`. -/
theorem eq_zero_of_sum_mem_eigenspace {ι : Type*} [Fintype ι] (A : Matrix (Fin n) (Fin n) K)
    (c : ι → K) (hc : Function.Injective c) (w : ι → Fin n → K)
    (hw : ∀ i, w i ∈ eigenspace A (c i)) (hsum : ∑ i, w i = 0) (i : ι) : w i = 0 := by
  classical
  have hind : iSupIndep fun j => eigenspace A (c j) := by
    have h := (Module.End.eigenspaces_iSupIndep (toLin' A)).comp hc
    convert h using 1
    funext j
    exact eigenspace_eq A (c j)
  have hd := (iSupIndep_def.mp hind) i
  have hwi : w i = -∑ j ∈ univ.erase i, w j := by
    rw [eq_neg_iff_add_eq_zero, add_sum_erase _ _ (mem_univ i), hsum]
  refine Submodule.disjoint_def.mp hd (w i) (hw i) ?_
  rw [hwi]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
  exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (ne_of_mem_erase hj) (hw j))

/-- Bases of eigenspaces for distinct numbers, put together, are linearly independent. -/
theorem linearIndependent_sigma_eigenspace {ι : Type*} [Finite ι]
    (A : Matrix (Fin n) (Fin n) K) (c : ι → K) (hc : Function.Injective c) {m : ι → ℕ}
    (b : ∀ i, Basis (Fin (m i)) K (eigenspace A (c i))) :
    LinearIndependent K (fun p : Σ i, Fin (m i) => (b p.1 p.2 : Fin n → K)) := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  rw [Fintype.sum_sigma] at hg
  have hw := eq_zero_of_sum_mem_eigenspace A c hc (fun i => ∑ j, g ⟨i, j⟩ • (b i j : Fin n → K))
    (fun i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (b i j).2) hg
  obtain ⟨i, j⟩ := p
  have h0 : ∑ j, g ⟨i, j⟩ • b i j = 0 := by
    apply Subtype.ext
    simpa using hw i
  exact Fintype.linearIndependent_iff.mp (b i).linearIndependent (fun j => g ⟨i, j⟩) h0 j

/-- The dimensions of the eigenspaces for distinct numbers add up to at most `n`. -/
theorem sum_finrank_eigenspace_le {ι : Type*} [Fintype ι] (A : Matrix (Fin n) (Fin n) K)
    (c : ι → K) (hc : Function.Injective c) :
    ∑ i, finrank K (eigenspace A (c i)) ≤ n := by
  have h := (linearIndependent_sigma_eigenspace A c hc
    fun i => Module.finBasis K (eigenspace A (c i))).fintype_card_le_finrank
  simpa [Fintype.card_sigma] using h

/-- Let `λ_1, ..., λ_k` be distinct eigenvalues of `A`, and for each `i` let `B_i` be a basis of
`E_λi`. Then the list of all vectors in `B_1, ..., B_k` is linearly independent. So
`dim E_λ1 + ... + dim E_λk ≤ n`.

In Lean: the numbers `λ_i` need not be eigenvalues; for the other numbers the eigenspace is
`{0}` and its basis is empty. -/
@[book "prop:eig-union-independent"]
theorem eig_union_independent {k : ℕ} (A : Matrix (Fin n) (Fin n) K) (c : Fin k → K)
    (hc : Function.Injective c) {m : Fin k → ℕ}
    (b : ∀ i, Basis (Fin (m i)) K (eigenspace A (c i))) :
    LinearIndependent K (fun p : Σ i, Fin (m i) => (b p.1 p.2 : Fin n → K)) ∧
      ∑ i, finrank K (eigenspace A (c i)) ≤ n :=
  ⟨linearIndependent_sigma_eigenspace A c hc b, sum_finrank_eigenspace_le A c hc⟩

/-! ### Diagonalization -/

/-- An `n × n` matrix `A` is diagonalizable if there are an invertible `n × n` matrix `P` and a
diagonal matrix `D` with `A = P D P⁻¹`. -/
@[book "def:diagonalizable"]
def IsDiagonalizable (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ P D : Matrix (Fin n) (Fin n) K, IsUnit P ∧ D.IsDiag ∧ A = P * D * P⁻¹

/-- For an invertible `P`, `A = P D P⁻¹` exactly when `A P = P D`. -/
theorem eq_mul_mul_inv_iff (A P D : Matrix (Fin n) (Fin n) K) (hP : IsUnit P) :
    A = P * D * P⁻¹ ↔ A * P = P * D := by
  have hd : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  constructor
  · intro h
    rw [h, Matrix.mul_assoc, nonsing_inv_mul P hd, Matrix.mul_one]
  · intro h
    rw [← h, Matrix.mul_assoc, mul_nonsing_inv P hd, Matrix.mul_one]

/-- `A P = P D` with `D` diagonal says that column `j` of `P` is sent to `d_j` times itself. -/
theorem mul_eq_mul_diagonal_iff (A P : Matrix (Fin n) (Fin n) K) (d : Fin n → K) :
    A * P = P * diagonal d ↔ ∀ j, A *ᵥ P.col j = d j • P.col j := by
  constructor
  · intro h j
    funext i
    have := congrFun (congrFun h i) j
    rw [mul_diagonal, Matrix.mul_apply] at this
    change ∑ k, A i k * P k j = d j * P i j
    rw [this, mul_comm]
  · intro h
    ext i j
    have := congrFun (h j) i
    change ∑ k, A i k * P k j = d j * P i j at this
    rw [mul_diagonal, Matrix.mul_apply, this, mul_comm]

/-- The matrix whose columns are the vectors `v j`. -/
def ofCols (v : Fin n → Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => v j i

/-- A square matrix whose columns are linearly independent is invertible. -/
theorem isUnit_of_linIndep_cols (P : Matrix (Fin n) (Fin n) K) (h : LinIndep K P.col) :
    IsUnit P := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx, hPx⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  rw [← sum_smul_col] at hPx
  exact hx (funext (h x hPx))

/-- The columns of an invertible matrix form a basis. -/
theorem isBasis_cols_of_isUnit (P : Matrix (Fin n) (Fin n) K) (hP : IsUnit P) :
    IsBasis K P.col :=
  ((n_vectors_basis (dim_fin_fun n) P.col).1
    ((linIndep_iff _).mpr (linearIndependent_cols_of_isUnit hP)))

/-- A basis of eigenvectors gives a diagonalization. -/
theorem isDiagonalizable_of_isBasis (A : Matrix (Fin n) (Fin n) K) (v : Fin n → Fin n → K)
    (hb : IsBasis K v) (hv : ∀ i, IsEigenvector A (v i)) : IsDiagonalizable A := by
  choose d hd using fun i => (hv i).2
  have hP : IsUnit (ofCols v) := isUnit_of_linIndep_cols _ hb.1
  refine ⟨ofCols v, diagonal d, hP, isDiag_diagonal d, ?_⟩
  rw [eq_mul_mul_inv_iff _ _ _ hP, mul_eq_mul_diagonal_iff]
  exact hd

section Criterion

variable [DecidableEq K]

/-- The finite set of the eigenvalues of `A`: the roots of `p_A`. -/
noncomputable def eigenvalues (A : Matrix (Fin n) (Fin n) K) : Finset K :=
  (charPoly A).roots.toFinset

theorem mem_eigenvalues (A : Matrix (Fin n) (Fin n) K) (c : K) :
    c ∈ eigenvalues A ↔ IsEigenvalue A c := by
  rw [eigenvalues, Multiset.mem_toFinset, mem_roots (charPoly_monic A).ne_zero, IsRoot.def,
    isEigenvalue_iff_eval_charPoly]

omit [DecidableEq K] in
/-- The eigenspace of a number that is not an eigenvalue has dimension 0. -/
theorem finrank_eigenspace_eq_zero {A : Matrix (Fin n) (Fin n) K} {c : K}
    (h : ¬IsEigenvalue A c) : finrank K (eigenspace A c) = 0 := by
  rw [isEigenvalue_iff_eigenspace_ne_bot, not_not] at h
  rw [h, finrank_bot]

/-- The dimensions of all the eigenspaces add up to at most `n`. -/
theorem sum_finrank_eigenvalues_le (A : Matrix (Fin n) (Fin n) K) :
    ∑ c ∈ eigenvalues A, finrank K (eigenspace A c) ≤ n := by
  rw [← sum_coe_sort]
  exact sum_finrank_eigenspace_le A (fun c : eigenvalues A => (c : K)) Subtype.val_injective

/-- A basis of eigenvectors forces the dimensions of the eigenspaces to add up to at least
`n`. -/
theorem le_sum_finrank_of_isBasis (A : Matrix (Fin n) (Fin n) K) (v : Fin n → Fin n → K)
    (hb : IsBasis K v) (hv : ∀ i, IsEigenvector A (v i)) :
    n ≤ ∑ c ∈ eigenvalues A, finrank K (eigenspace A c) := by
  choose d hd using fun i => (hv i).2
  have hli : LinearIndependent K v := (linIndep_iff v).mp hb.1
  have hmem : ∀ i ∈ (univ : Finset (Fin n)), d i ∈ eigenvalues A := fun i _ =>
    (mem_eigenvalues A (d i)).mpr ⟨v i, (hv i).1, hd i⟩
  have hcard := card_eq_sum_card_fiberwise hmem
  rw [card_univ, Fintype.card_fin] at hcard
  refine hcard.le.trans (sum_le_sum fun c _ => ?_)
  let w : {i // d i = c} → eigenspace A c := fun i =>
    ⟨v i, by have h := hd i; rw [i.2] at h; rwa [mem_eigenspace_iff]⟩
  have hw : LinearIndependent K w := by
    apply LinearIndependent.of_comp (eigenspace A c).subtype
    exact hli.comp _ Subtype.val_injective
  have := hw.fintype_card_le_finrank
  rwa [Fintype.card_subtype] at this

/-- Dimensions of the eigenspaces that add up to `n` give a basis of eigenvectors. -/
theorem exists_isBasis_of_sum_finrank (A : Matrix (Fin n) (Fin n) K)
    (h : ∑ c ∈ eigenvalues A, finrank K (eigenspace A c) = n) :
    ∃ v : Fin n → Fin n → K, IsBasis K v ∧ ∀ i, IsEigenvector A (v i) := by
  let b := fun c : eigenvalues A => Module.finBasis K (eigenspace A (c : K))
  have hli := linearIndependent_sigma_eigenspace A (fun c : eigenvalues A => (c : K))
    Subtype.val_injective b
  have hcard : Fintype.card (Σ c : eigenvalues A, Fin (finrank K (eigenspace A (c : K)))) = n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [sum_coe_sort (eigenvalues A) fun c => finrank K (eigenspace A c), h]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let v : Fin n → Fin n → K := fun i => (b (e i).1 (e i).2 : Fin n → K)
  have hv : LinIndep K v := (linIndep_iff v).mpr (hli.comp e e.injective)
  refine ⟨v, (n_vectors_basis (dim_fin_fun n) v).1 hv, fun i => ?_⟩
  refine ⟨((linIndep_iff v).mp hv).ne_zero i, (e i).1, ?_⟩
  exact (mem_eigenspace_iff A _ _).mp (b (e i).1 (e i).2).2

/-- Let `A` be an `n × n` matrix. The following are equivalent.
(1) `A` is diagonalizable.
(2) `ℝⁿ` has a basis of eigenvectors of `A`.
(3) The dimensions of the eigenspaces of `A` add up to `n`.
When they hold, `A = P D P⁻¹`, where the columns of `P` are a basis of eigenvectors, and the
diagonal entries of `D` are the eigenvalues for these columns, in the same order.

In Lean: the field is any field `K`, and the sum in (3) runs over the finite set
`eigenvalues A`. -/
@[book "thm:diagonalizable-criterion"]
theorem diagonalizable_criterion (A : Matrix (Fin n) (Fin n) K) :
    [IsDiagonalizable A, ∃ v : Fin n → Fin n → K, IsBasis K v ∧ ∀ i, IsEigenvector A (v i),
        ∑ c ∈ eigenvalues A, finrank K (eigenspace A c) = n].TFAE ∧
      ∀ (P : Matrix (Fin n) (Fin n) K) (d : Fin n → K), IsBasis K P.col →
        (∀ j, A *ᵥ P.col j = d j • P.col j) → IsUnit P ∧ A = P * diagonal d * P⁻¹ := by
  refine ⟨?_, fun P d hb hd => ?_⟩
  · tfae_have 1 → 2 := by
      rintro ⟨P, D, hP, hD, hA⟩
      rw [← hD.diagonal_diag, eq_mul_mul_inv_iff _ _ _ hP, mul_eq_mul_diagonal_iff] at hA
      have hb := isBasis_cols_of_isUnit P hP
      refine ⟨P.col, hb, fun i => ⟨((linIndep_iff _).mp hb.1).ne_zero i, _, hA i⟩⟩
    tfae_have 2 → 1 := fun ⟨v, hb, hv⟩ => isDiagonalizable_of_isBasis A v hb hv
    tfae_have 2 → 3 := fun ⟨v, hb, hv⟩ =>
      le_antisymm (sum_finrank_eigenvalues_le A) (le_sum_finrank_of_isBasis A v hb hv)
    tfae_have 3 → 2 := exists_isBasis_of_sum_finrank A
    tfae_finish
  · have hP := isUnit_of_linIndep_cols P hb.1
    exact ⟨hP, (eq_mul_mul_inv_iff _ _ _ hP).mpr ((mul_eq_mul_diagonal_iff A P d).mpr hd)⟩

end Criterion

/-- An `n × n` matrix with `n` distinct real eigenvalues is diagonalizable.

In Lean: the eigenvalues lie in any field `K`. -/
@[book "cor:distinct-eigenvalues"]
theorem isDiagonalizable_of_distinct (A : Matrix (Fin n) (Fin n) K) (c : Fin n → K)
    (hc : Function.Injective c) (h : ∀ i, IsEigenvalue A (c i)) : IsDiagonalizable A := by
  choose v hv using h
  have hli := eigenvectors_independent A v c hc hv
  exact isDiagonalizable_of_isBasis A v ((n_vectors_basis (dim_fin_fun n) v).1 hli)
    fun i => ⟨(hv i).1, c i, (hv i).2⟩

/-! ### Multiplicities -/

/-- Let `λ` be an eigenvalue of the `n × n` matrix `A`. The algebraic multiplicity of `λ` is
the largest `m` such that `(t - λ)^m` divides `p_A(t)`.

In Lean: Mathlib's `Polynomial.rootMultiplicity`, defined for each number. -/
@[book "def:algebraic-multiplicity"]
noncomputable def algMult (A : Matrix (Fin n) (Fin n) K) (c : K) : ℕ :=
  (charPoly A).rootMultiplicity c

/-- `(t - λ)^m` divides `p_A(t)` exactly when `m` is at most the algebraic multiplicity. -/
theorem pow_dvd_charPoly_iff (A : Matrix (Fin n) (Fin n) K) (c : K) (m : ℕ) :
    (X - C c) ^ m ∣ charPoly A ↔ m ≤ algMult A c :=
  (le_rootMultiplicity_iff (charPoly_monic A).ne_zero).symm

/-- The geometric multiplicity of an eigenvalue `λ` of `A` is the dimension of its eigenspace,
`dim E_λ = n - rank(A - λ I)`. -/
@[book "def:geometric-multiplicity"]
noncomputable def geomMult (A : Matrix (Fin n) (Fin n) K) (c : K) : ℕ :=
  finrank K (eigenspace A c)

/-- The geometric multiplicity is `n - rank(A - λ I)`. -/
theorem geomMult_eq (A : Matrix (Fin n) (Fin n) K) (c : K) :
    geomMult A c = n - (A - c • (1 : Matrix (Fin n) (Fin n) K)).rank := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (A - c • (1 : Matrix (Fin n) (Fin n) K)).mulVecLin
  rw [finrank_fin_fun] at h
  rw [geomMult, eigenspace, nullSpace, Matrix.rank]
  omega

/-- Let `λ` be an eigenvalue of the `n × n` matrix `A`. Then
`1 ≤ dim E_λ ≤ (algebraic multiplicity of λ)`. -/
@[book "thm:multiplicity-bound"]
theorem multiplicity_bound {A : Matrix (Fin n) (Fin n) K} {c : K} (h : IsEigenvalue A c) :
    1 ≤ geomMult A c ∧ geomMult A c ≤ algMult A c := by
  refine ⟨?_, ?_⟩
  · rw [isEigenvalue_iff_eigenspace_ne_bot] at h
    rw [Nat.one_le_iff_ne_zero, geomMult]
    exact fun h0 => h (Submodule.finrank_eq_zero.mp h0)
  · rw [geomMult, algMult, eigenspace_eq, charPoly_eq_charpoly, ← charpoly_toLin']
    exact LinearMap.finrank_eigenspace_le _ _

/-- Let `A` be an `n × n` matrix whose characteristic polynomial is a product of real linear
factors, `p_A(t) = (t - λ_1)^m_1 ... (t - λ_k)^m_k` with distinct `λ_i`. Then `A` is
diagonalizable exactly when `dim E_λi = m_i` for every `i`. -/
@[book "cor:eig-diagonalizable-multiplicities"]
theorem isDiagonalizable_iff_multiplicities {k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (c : Fin k → K) (hc : Function.Injective c) (m : Fin k → ℕ)
    (hp : charPoly A = ∏ i, (X - C (c i)) ^ m i) :
    IsDiagonalizable A ↔ ∀ i, geomMult A (c i) = m i := by
  classical
  -- the algebraic multiplicity of `c i` is `m i`
  have halg : ∀ i, algMult A (c i) = m i := by
    intro i
    have hsplit : charPoly A = (X - C (c i)) ^ m i * ∏ j ∈ univ.erase i, (X - C (c j)) ^ m j := by
      rw [hp, mul_prod_erase univ (fun j => (X - C (c j)) ^ m j) (mem_univ i)]
    have hne : ∀ j ∈ univ.erase i, c i - c j ≠ 0 := fun j hj =>
      sub_ne_zero.mpr fun h => ne_of_mem_erase hj (hc h).symm
    have hroot : ¬IsRoot (∏ j ∈ univ.erase i, (X - C (c j)) ^ m j) (c i) := by
      rw [IsRoot.def, eval_prod, prod_eq_zero_iff]
      rintro ⟨j, hj, h0⟩
      rw [eval_pow, eval_sub, eval_X, eval_C] at h0
      exact hne j hj (pow_eq_zero_iff'.mp h0).1
    rw [algMult, hsplit, rootMultiplicity_mul, rootMultiplicity_X_sub_C_pow,
      rootMultiplicity_eq_zero hroot, add_zero]
    rw [← hsplit]
    exact (charPoly_monic A).ne_zero
  -- the geometric multiplicity is at most `m i`
  have hle : ∀ i, geomMult A (c i) ≤ m i := by
    intro i
    by_cases h : IsEigenvalue A (c i)
    · rw [← halg i]
      exact (multiplicity_bound h).2
    · rw [geomMult, finrank_eigenspace_eq_zero h]
      exact Nat.zero_le _
  -- the `m i` add up to `n`
  have hsum : ∑ i, m i = n := by
    have h := (charPoly_coefficients A).2.2.1
    rw [hp, natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C (c i)).pow (m i)] at h
    simpa [natDegree_pow, natDegree_X_sub_C] using h
  -- each eigenvalue is one of the `c i`
  have hsub : eigenvalues A ⊆ univ.image c := by
    intro x hx
    rw [mem_eigenvalues, isEigenvalue_iff_eval_charPoly, hp, eval_prod, prod_eq_zero_iff] at hx
    obtain ⟨i, _, h0⟩ := hx
    rw [eval_pow, eval_sub, eval_X, eval_C] at h0
    exact mem_image.mpr ⟨i, mem_univ i, (sub_eq_zero.mp (pow_eq_zero_iff'.mp h0).1).symm⟩
  have hgeom : ∑ x ∈ eigenvalues A, finrank K (eigenspace A x) = ∑ i, geomMult A (c i) := by
    rw [sum_subset hsub fun x _ hx => finrank_eigenspace_eq_zero
      ((mem_eigenvalues A x).not.mp hx), sum_image fun i _ j _ h => hc h]
    rfl
  have hcrit : IsDiagonalizable A ↔ ∑ x ∈ eigenvalues A, finrank K (eigenspace A x) = n :=
    (diagonalizable_criterion A).1.out 1 3
  have key := sum_eq_sum_iff_of_le (s := univ) fun i _ => hle i
  rw [hsum] at key
  rw [hcrit, hgeom]
  exact key.trans ⟨fun h i => h i (mem_univ i), fun h i _ => h i⟩

/-! ### Complex eigenvalues -/

/-- Let `A` be an `n × n` matrix with the complex eigenvalues `λ_1, ..., λ_n`, listed with
their algebraic multiplicities. Then `λ_1 + ... + λ_n = tr A` and `λ_1 ... λ_n = det A`.

In Lean: `A` is a complex matrix (a real matrix is a complex one), and its eigenvalues with
their multiplicities are the multiset of the roots of `p_A`. -/
@[book "thm:trace-det-eigenvalues"]
theorem trace_det_eigenvalues (A : Matrix (Fin n) (Fin n) ℂ) :
    (charPoly A).roots.sum = A.trace ∧ (charPoly A).roots.prod = A.det := by
  rw [charPoly_eq_charpoly]
  exact ⟨(trace_eq_sum_roots_charpoly A).symm, (det_eq_prod_roots_charpoly A).symm⟩

/-- Let `A` be a real `n × n` matrix. If `A v = λ v` with `v ≠ 0`, then `A v̄ = λ̄ v̄`. So the
non-real eigenvalues of `A` come in pairs `λ, λ̄`, with conjugate eigenvectors.

In Lean: `A` acts on `ℂⁿ` as `A.map (↑)`, and the conjugate of a vector is `star v`. -/
@[book "prop:eig-conjugate"]
theorem eig_conjugate (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℂ) (c : ℂ) (hv : v ≠ 0)
    (h : A.map (↑) *ᵥ v = c • v) :
    star v ≠ 0 ∧ A.map (↑) *ᵥ star v = star c • star v := by
  refine ⟨fun h0 => hv (star_eq_zero.mp h0), ?_⟩
  funext i
  have hi := congrArg star (congrFun h i)
  simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, star_sum,
    star_mul', Pi.star_apply] at hi ⊢
  simpa [Complex.star_def] using hi

/-- Let `A` be a real `2 × 2` matrix with an eigenvalue `λ = a - b i`, where `a, b` are real and
`b ≠ 0`. Let `v = x + i y` be an eigenvector for `λ`, with `x, y` in `ℝ²`. Then the real matrix
`P = [x y]` is invertible, and `A = P C P⁻¹` with `C = [[a, -b], [b, a]]`. -/
@[book "prop:eig-real-form"]
theorem eig_real_form (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) (hb : b ≠ 0) (x y : Fin 2 → ℝ)
    (hv : (fun i => (x i : ℂ) + y i * Complex.I) ≠ 0)
    (h : A.map (↑) *ᵥ (fun i => (x i : ℂ) + y i * Complex.I) =
      ((a : ℂ) - b * Complex.I) • fun i => (x i : ℂ) + y i * Complex.I) :
    IsUnit !![x 0, y 0; x 1, y 1] ∧
      A = !![x 0, y 0; x 1, y 1] * !![a, -b; b, a] * (!![x 0, y 0; x 1, y 1])⁻¹ := by
  -- the real and the imaginary parts of `A v = λ v`
  have hre : ∀ i, A i 0 * x 0 + A i 1 * x 1 = a * x i + b * y i := by
    intro i
    have := congrArg Complex.re (congrFun h i)
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
  have him : ∀ i, A i 0 * y 0 + A i 1 * y 1 = a * y i - b * x i := by
    intro i
    have := congrArg Complex.im (congrFun h i)
    simp [mulVec, dotProduct, Fin.sum_univ_two] at this
    linarith
  set P : Matrix (Fin 2) (Fin 2) ℝ := !![x 0, y 0; x 1, y 1] with hPdef
  set C : Matrix (Fin 2) (Fin 2) ℝ := !![a, -b; b, a] with hCdef
  have hAP : A * P = P * C := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, C, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith [hre 0, hre 1, him 0, him 1]
  have hP : IsUnit P := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨u, hu, hPu⟩ := exists_mulVec_eq_zero_iff.mpr hdet
    have hPCu : P *ᵥ (C *ᵥ u) = 0 := by
      rw [mulVec_mulVec, ← hAP, ← mulVec_mulVec, hPu, mulVec_zero]
    have e1 : x 0 * u 0 + y 0 * u 1 = 0 := by
      have := congrFun hPu 0
      simp [P, mulVec, dotProduct, Fin.sum_univ_two] at this
      linarith
    have e2 : x 1 * u 0 + y 1 * u 1 = 0 := by
      have := congrFun hPu 1
      simp [P, mulVec, dotProduct, Fin.sum_univ_two] at this
      linarith
    have e3 : x 0 * (a * u 0 - b * u 1) + y 0 * (b * u 0 + a * u 1) = 0 := by
      have := congrFun hPCu 0
      simp [P, C, mulVec, dotProduct, Fin.sum_univ_two] at this
      linarith
    have e4 : x 1 * (a * u 0 - b * u 1) + y 1 * (b * u 0 + a * u 1) = 0 := by
      have := congrFun hPCu 1
      simp [P, C, mulVec, dotProduct, Fin.sum_univ_two] at this
      linarith
    have hs : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
      intro h0
      have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      apply hu
      funext i
      fin_cases i <;> simp [hu0, hu1]
    have f1 : y 0 * u 0 - x 0 * u 1 = 0 := by
      have : b * (y 0 * u 0 - x 0 * u 1) = 0 := by linear_combination e3 - a * e1
      exact (mul_eq_zero.mp this).resolve_left hb
    have f2 : y 1 * u 0 - x 1 * u 1 = 0 := by
      have : b * (y 1 * u 0 - x 1 * u 1) = 0 := by linear_combination e4 - a * e2
      exact (mul_eq_zero.mp this).resolve_left hb
    have gx0 : x 0 = 0 := by
      have : x 0 * (u 0 ^ 2 + u 1 ^ 2) = 0 := by linear_combination u 0 * e1 - u 1 * f1
      exact (mul_eq_zero.mp this).resolve_right hs
    have gy0 : y 0 = 0 := by
      have : y 0 * (u 0 ^ 2 + u 1 ^ 2) = 0 := by linear_combination u 1 * e1 + u 0 * f1
      exact (mul_eq_zero.mp this).resolve_right hs
    have gx1 : x 1 = 0 := by
      have : x 1 * (u 0 ^ 2 + u 1 ^ 2) = 0 := by linear_combination u 0 * e2 - u 1 * f2
      exact (mul_eq_zero.mp this).resolve_right hs
    have gy1 : y 1 = 0 := by
      have : y 1 * (u 0 ^ 2 + u 1 ^ 2) = 0 := by linear_combination u 1 * e2 + u 0 * f2
      exact (mul_eq_zero.mp this).resolve_right hs
    apply hv
    funext i
    fin_cases i <;> simp [gx0, gy0, gx1, gy1]
  exact ⟨hP, (eq_mul_mul_inv_iff A P C hP).mpr hAP⟩

/-! ### Recurrences -/

/-- Let `A` be an `n × n` matrix with a basis of eigenvectors `v_1, ..., v_n` and the
eigenvalues `λ_1, ..., λ_n`. Write the start as `u_0 = c_1 v_1 + ... + c_n v_n`. Then the
solution of `u_(k+1) = A u_k` is `u_k = A^k u_0 = c_1 λ_1^k v_1 + ... + c_n λ_n^k v_n`.

In Lean: the basis only ensures that each start has such numbers `c_i`; the formula holds for
any eigenvectors. -/
@[book "prop:eig-recurrence"]
theorem eig_recurrence (A : Matrix (Fin n) (Fin n) K) (v : Fin n → Fin n → K) (lam : Fin n → K)
    (hv : ∀ i, A *ᵥ v i = lam i • v i) (c : Fin n → K) (u : ℕ → Fin n → K)
    (hu0 : u 0 = ∑ i, c i • v i) (hu : ∀ k, u (k + 1) = A *ᵥ u k) (k : ℕ) :
    u k = (A ^ k) *ᵥ u 0 ∧ u k = ∑ i, (c i * lam i ^ k) • v i := by
  have h1 : u k = (A ^ k) *ᵥ u 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [hu, ih, mulVec_mulVec, ← pow_succ']
  refine ⟨h1, ?_⟩
  rw [h1, hu0, mulVec_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_smul, pow_mulVec_of_eigen (hv i), smul_smul]

/-- If `λ^2 - p λ - q` has two distinct roots `r_1` and `r_2`, then each solution of
`a_(k+2) = p a_(k+1) + q a_k` has the form `a_k = c_1 r_1^k + c_2 r_2^k`, where the numbers
`c_1, c_2` are fixed by `a_0` and `a_1`.

In Lean: "fixed" is the uniqueness of the pair `(c_1, c_2)`. -/
@[book "cor:eig-two-term"]
theorem eig_two_term {p q r₁ r₂ : K} (hr : r₁ ≠ r₂) (h₁ : r₁ ^ 2 - p * r₁ - q = 0)
    (h₂ : r₂ ^ 2 - p * r₂ - q = 0) (a : ℕ → K) (ha : ∀ k, a (k + 2) = p * a (k + 1) + q * a k) :
    ∃! c : K × K, ∀ k, a k = c.1 * r₁ ^ k + c.2 * r₂ ^ k := by
  have hd : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : K, c₁ * (r₁ - r₂) = a 1 - r₂ * a 0 :=
    ⟨_, div_mul_cancel₀ _ hd⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : K, c₂ * (r₁ - r₂) = r₁ * a 0 - a 1 :=
    ⟨_, div_mul_cancel₀ _ hd⟩
  refine ⟨(c₁, c₂), ?_, ?_⟩
  · have key : ∀ k, a k = c₁ * r₁ ^ k + c₂ * r₂ ^ k ∧
        a (k + 1) = c₁ * r₁ ^ (k + 1) + c₂ * r₂ ^ (k + 1) := by
      intro k
      induction k with
      | zero =>
        refine ⟨?_, ?_⟩
        · have : (a 0 - (c₁ + c₂)) * (r₁ - r₂) = 0 := by linear_combination -hc₁ - hc₂
          simpa [sub_eq_zero] using (mul_eq_zero.mp this).resolve_right hd
        · have : (a 1 - (c₁ * r₁ + c₂ * r₂)) * (r₁ - r₂) = 0 := by
            linear_combination -r₁ * hc₁ - r₂ * hc₂
          simpa [sub_eq_zero] using (mul_eq_zero.mp this).resolve_right hd
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        rw [ha k]
        linear_combination p * ih.2 + q * ih.1 - c₁ * r₁ ^ k * h₁ - c₂ * r₂ ^ k * h₂
    exact fun k => (key k).1
  · rintro ⟨d₁, d₂⟩ hd'
    have e0 := hd' 0
    have e1 := hd' 1
    simp only [pow_zero, mul_one, pow_one] at e0 e1
    have g₁ : (d₁ - c₁) * (r₁ - r₂) = 0 := by linear_combination -e1 + r₂ * e0 - hc₁
    have g₂ : (d₂ - c₂) * (r₁ - r₂) = 0 := by linear_combination e1 - r₁ * e0 - hc₂
    rw [Prod.mk.injEq, ← sub_eq_zero, ← sub_eq_zero (a := d₂)]
    exact ⟨(mul_eq_zero.mp g₁).resolve_right hd, (mul_eq_zero.mp g₂).resolve_right hd⟩

/-! ### The power method -/

/-- The Rayleigh quotient of an `n × n` matrix `A` at a nonzero vector `x` is
`R(x) = (x · A x) / (x · x)`. If `A x = λ x`, then `R(x) = λ`. Also `R(c x) = R(x)` for each
number `c ≠ 0`.

In Lean: the quotient is defined at each vector; it is `0` at `x = 0`. -/
@[book "def:eig-rayleigh"]
noncomputable def eigRayleigh (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) : ℝ :=
  (x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ x)

theorem eigRayleigh_of_eigen {A : Matrix (Fin n) (Fin n) ℝ} {x : Vec n} {c : ℝ} (hx : x ≠ 0)
    (h : A *ᵥ x = c • x) : eigRayleigh A x = c := by
  have h0 : x ⬝ᵥ x ≠ 0 := fun h0 => hx (dotProduct_self_eq_zero.mp h0)
  rw [eigRayleigh, h, dotProduct_smul, smul_eq_mul, mul_div_assoc, div_self h0, mul_one]

theorem eigRayleigh_smul (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) {c : ℝ} (hc : c ≠ 0) :
    eigRayleigh A (c • x) = eigRayleigh A x := by
  simp only [eigRayleigh, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ (mul_ne_zero hc hc)]

/-- The length of a sum is at most the sum of the lengths. -/
theorem length_sum_le {ι : Type*} (s : Finset ι) (f : ι → Vec n) :
    length (∑ i ∈ s, f i) ≤ ∑ i ∈ s, length (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    exact ((length_rules (0 : Vec n) 1).2.mpr rfl).le
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (triangle_inequality _ _).trans (by linarith)

/-- Let `A` be an `n × n` matrix with a basis of eigenvectors `v_1, ..., v_n` and real
eigenvalues `λ_1, ..., λ_n`, ordered so that `|λ_1| > |λ_2| ≥ |λ_3| ≥ ... ≥ |λ_n|`. Let
`x_0 = c_1 v_1 + ... + c_n v_n` with `c_1 ≠ 0`. Then
`A^k x_0 / (c_1 λ_1^k) = v_1 + e_k` with `‖e_k‖ ≤ K |λ_2 / λ_1|^k`, where
`K = ∑_(i ≥ 2) |c_i / c_1| ‖v_i‖` does not depend on `k`. So the direction of `A^k x_0`
approaches the direction of `v_1`, and `R(A^k x_0) → λ_1` as `k → ∞`.

In Lean: the size is `n + 2`, so that `λ_1` and `λ_2` exist, and the indices start at `0`: the
book's `λ_1, λ_2` are `μ 0, μ 1`. The norm is the length of Chapter 1. -/
@[book "prop:power-method"]
theorem power_method (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (v : Fin (n + 2) → Vec (n + 2))
    (μ : Fin (n + 2) → ℝ) (hb : IsBasis ℝ v) (hv : ∀ i, A *ᵥ v i = μ i • v i)
    (h01 : |μ 1| < |μ 0|) (hord : ∀ i j : Fin (n + 2), 1 ≤ i → i ≤ j → |μ j| ≤ |μ i|)
    (c : Fin (n + 2) → ℝ) (hc : c 0 ≠ 0) (x₀ : Vec (n + 2)) (hx : x₀ = ∑ i, c i • v i) :
    (∀ k : ℕ, length ((c 0 * μ 0 ^ k)⁻¹ • (A ^ k *ᵥ x₀) - v 0) ≤
        (∑ i ∈ univ.erase 0, |c i / c 0| * length (v i)) * |μ 1 / μ 0| ^ k) ∧
      Tendsto (fun k : ℕ => (c 0 * μ 0 ^ k)⁻¹ • (A ^ k *ᵥ x₀)) atTop (𝓝 (v 0)) ∧
      Tendsto (fun k : ℕ => eigRayleigh A (A ^ k *ᵥ x₀)) atTop (𝓝 (μ 0)) := by
  have hμ0 : μ 0 ≠ 0 := abs_pos.mp ((abs_nonneg _).trans_lt h01)
  have hs : ∀ k : ℕ, c 0 * μ 0 ^ k ≠ 0 := fun k => mul_ne_zero hc (pow_ne_zero k hμ0)
  have hv0 : v 0 ≠ 0 := ((linIndep_iff v).mp hb.1).ne_zero 0
  -- the error term
  have herr : ∀ k : ℕ, (c 0 * μ 0 ^ k)⁻¹ • (A ^ k *ᵥ x₀) - v 0 =
      ∑ i ∈ univ.erase 0, (c i / c 0 * (μ i / μ 0) ^ k) • v i := by
    intro k
    rw [hx, mulVec_sum, smul_sum, ← add_sum_erase _ _ (mem_univ 0)]
    rw [mulVec_smul, pow_mulVec_of_eigen (hv 0), smul_smul, smul_smul,
      show (c 0 * μ 0 ^ k)⁻¹ * c 0 * μ 0 ^ k = 1 by rw [mul_assoc]; exact inv_mul_cancel₀ (hs k),
      one_smul, add_sub_cancel_left]
    refine sum_congr rfl fun i _ => ?_
    rw [mulVec_smul, pow_mulVec_of_eigen (hv i), smul_smul, smul_smul, div_pow]
    congr 1
    field_simp
  have hbound : ∀ k : ℕ, length ((c 0 * μ 0 ^ k)⁻¹ • (A ^ k *ᵥ x₀) - v 0) ≤
      (∑ i ∈ univ.erase 0, |c i / c 0| * length (v i)) * |μ 1 / μ 0| ^ k := by
    intro k
    rw [herr, sum_mul]
    refine (length_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [(length_rules _ _).1, abs_mul, abs_pow]
    have h1i : (1 : Fin (n + 2)) ≤ i := by
      have := ne_of_mem_erase hi
      rw [Fin.le_iff_val_le_val, Fin.val_one]
      rw [Ne, Fin.ext_iff, Fin.val_zero] at this
      omega
    have hle : |μ i / μ 0| ^ k ≤ |μ 1 / μ 0| ^ k := by
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
      rw [abs_div, abs_div]
      exact div_le_div_of_nonneg_right (hord 1 i le_rfl h1i) (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left hle (abs_nonneg (c i / c 0))
    nlinarith [length_nonneg (v i)]
  -- convergence of the scaled vectors
  have hr : |μ 1 / μ 0| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.mpr hμ0)]
    exact h01
  have hlim : Tendsto (fun k : ℕ => (c 0 * μ 0 ^ k)⁻¹ • (A ^ k *ᵥ x₀)) atTop (𝓝 (v 0)) := by
    have hE : Tendsto (fun k : ℕ => toEuclidean ((c 0 * μ 0 ^ k)⁻¹ • (A ^ k *ᵥ x₀))) atTop
        (𝓝 (toEuclidean (v 0))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hr).const_mul
        (∑ i ∈ univ.erase 0, |c i / c 0| * length (v i))
      rw [mul_zero] at h0
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h0
      rw [← WithLp.toLp_sub, ← length_eq_norm]
      exact hbound k
    exact ((PiLp.continuous_ofLp 2 fun _ : Fin (n + 2) => ℝ).tendsto _).comp hE
  refine ⟨hbound, hlim, ?_⟩
  -- convergence of the Rayleigh quotients
  have hcont : ContinuousAt (eigRayleigh A) (v 0) := by
    have hf : Continuous fun x : Vec (n + 2) => x ⬝ᵥ A *ᵥ x :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have hg : Continuous fun x : Vec (n + 2) => x ⬝ᵥ x := continuous_id.dotProduct continuous_id
    exact hf.continuousAt.div hg.continuousAt fun h0 => hv0 (dotProduct_self_eq_zero.mp h0)
  have := hcont.tendsto.comp hlim
  rw [eigRayleigh_of_eigen hv0 (hv 0)] at this
  refine this.congr fun k => ?_
  exact eigRayleigh_smul A _ (inv_ne_zero (hs k))

end Math3.A1
