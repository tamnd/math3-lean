/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.UnitaryGroup
import Math3.A2.Ch08Complex

/-!
# A2 Chapter 9: the spectral theorems

This module states and proves the results of Chapter 9 of the volume A2.

* Schur forms of a complex matrix.
* Normal operators and normal matrices, the norm test for a normal operator, and the kernel, the
  eigenvectors and the orthogonality of the eigenvectors of a normal operator.
* Schur's theorem, for operators and for matrices, by induction on the dimension.
* A normal upper triangular matrix is diagonal, and the complex spectral theorem, for operators
  and for matrices.
* Positive and positive definite operators, with their link to Mathlib's
  `LinearMap.IsPositive`, and square roots.
* Positive operators have eigenvalues at least `0`, `R^* R` is positive, and a positive square
  root `R` of `T` gives `T = R^* R`.
* Polar decompositions.

The real normal form, commuting normal operators, the existence and the uniqueness of the
positive square root, the existence of the polar decomposition and the singular value
decomposition are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A2

open scoped InnerProductSpace ComplexConjugate Matrix

/-! ### Schur forms -/

/-- Let `A` be a complex `n × n` matrix. A Schur form of `A` is an upper triangular matrix `T`
with `A = Q T Q^*` for a unitary matrix `Q`.

In Lean: `T` is upper triangular when `T.BlockTriangular id`, that is, `T i j = 0` for `j < i`. -/
@[book "def:spec-schur-form"]
def SpecSchurForm {n : ℕ} (A T : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  T.BlockTriangular id ∧ ∃ Q ∈ Matrix.unitaryGroup (Fin n) ℂ, A = Q * T * Qᴴ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-! ### Normal operators -/

/-- An operator `T` on a finite-dimensional inner product space is normal when `T^* T = T T^*`. -/
@[book "def:spec-normal"]
def SpecNormal (T : V →ₗ[ℂ] V) : Prop :=
  LinearMap.adjoint T * T = T * LinearMap.adjoint T

/-- A square complex matrix `A` with `A^* A = A A^*` is a normal matrix.

In Lean: by `specNormalMatrix_iff`, these are the matrices with Mathlib's `IsStarNormal`. -/
@[book "def:spec-normal"]
def SpecNormalMatrix {n : Type*} [Fintype n] (A : Matrix n n ℂ) : Prop :=
  Aᴴ * A = A * Aᴴ

/-- The normal matrices are the matrices with Mathlib's `IsStarNormal`. -/
theorem specNormalMatrix_iff {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    SpecNormalMatrix A ↔ IsStarNormal A := by
  rw [isStarNormal_iff, Matrix.star_eq_conjTranspose]
  rfl

/-- `‖Tv‖² = re ⟨T^* T v, v⟩`. -/
theorem norm_sq_eq_re_inner_adjoint_mul (T : V →ₗ[ℂ] V) (v : V) :
    (‖T v‖ : ℂ) ^ 2 = ⟪(LinearMap.adjoint T * T) v, v⟫_ℂ := by
  rw [mul_apply_eq_comp, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
  rfl

/-- An operator `T` on a finite-dimensional complex inner product space is normal if and only if
`‖Tv‖ = ‖T^* v‖` for every vector `v`. -/
@[book "prop:spec-normal-norm"]
theorem spec_normal_norm (T : V →ₗ[ℂ] V) :
    SpecNormal T ↔ ∀ v : V, ‖T v‖ = ‖LinearMap.adjoint T v‖ := by
  have key : ∀ v : V, (‖LinearMap.adjoint T v‖ : ℂ) ^ 2 =
      ⟪(T * LinearMap.adjoint T) v, v⟫_ℂ := by
    intro v
    have h := norm_sq_eq_re_inner_adjoint_mul (LinearMap.adjoint T) v
    rwa [LinearMap.adjoint_adjoint] at h
  constructor
  · intro h v
    have h1 := norm_sq_eq_re_inner_adjoint_mul T v
    rw [h, ← key v] at h1
    have h2 : ‖T v‖ ^ 2 = ‖LinearMap.adjoint T v‖ ^ 2 := by exact_mod_cast h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
  · intro h
    have h0 : LinearMap.adjoint T * T - T * LinearMap.adjoint T = 0 := by
      rw [← inner_map_self_eq_zero]
      intro v
      rw [LinearMap.sub_apply, inner_sub_left, ← norm_sq_eq_re_inner_adjoint_mul, ← key, h v,
        sub_self]
    exact sub_eq_zero.mp h0

/-- If `T` is normal, then `T - μ` is normal. -/
theorem specNormal_sub (T : V →ₗ[ℂ] V) (hT : SpecNormal T) (μ : ℂ) :
    SpecNormal (T - algebraMap ℂ (V →ₗ[ℂ] V) μ) ∧
      LinearMap.adjoint (T - algebraMap ℂ (V →ₗ[ℂ] V) μ) =
        LinearMap.adjoint T - algebraMap ℂ (V →ₗ[ℂ] V) (conj μ) := by
  have hadj : LinearMap.adjoint (T - algebraMap ℂ (V →ₗ[ℂ] V) μ) =
      LinearMap.adjoint T - algebraMap ℂ (V →ₗ[ℂ] V) (conj μ) := by
    rw [map_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      LinearMap.adjoint.map_smulₛₗ]
    congr 2
    exact LinearMap.adjoint_id
  refine ⟨?_, hadj⟩
  unfold SpecNormal
  rw [hadj]
  have hc : Commute (LinearMap.adjoint T) T := hT
  have h1 := Algebra.commute_algebraMap_left (conj μ) T
  have h2 := Algebra.commute_algebraMap_left μ (LinearMap.adjoint T)
  have h3 := Algebra.commute_algebraMap_left μ (algebraMap ℂ (V →ₗ[ℂ] V) (conj μ))
  exact (((hc.sub_right h2.symm).sub_left (h1.sub_right h3.symm))).eq

/-- Let `T` be normal. Then:

1. `ker T = ker T^*`;
2. if `Tv = λv`, then `T^* v = conj λ v`;
3. eigenvectors of `T` for different eigenvalues are orthogonal.

In Lean: the eigenvectors are any vectors `u` and `v` with `Tu = au` and `Tv = bv`, for
`a ≠ b`. -/
@[book "prop:spec-normal-eigen"]
theorem spec_normal_eigen (T : V →ₗ[ℂ] V) (hT : SpecNormal T) :
    LinearMap.ker T = LinearMap.ker (LinearMap.adjoint T) ∧
    (∀ (μ : ℂ) (v : V), T v = μ • v → LinearMap.adjoint T v = conj μ • v) ∧
    ∀ (a b : ℂ) (u v : V), a ≠ b → T u = a • u → T v = b • v → ⟪u, v⟫_ℂ = 0 := by
  have hker : ∀ S : V →ₗ[ℂ] V, SpecNormal S →
      LinearMap.ker S = LinearMap.ker (LinearMap.adjoint S) := by
    intro S hS
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← norm_eq_zero, (spec_normal_norm S).mp hS v,
      norm_eq_zero]
  have heig : ∀ (μ : ℂ) (v : V), T v = μ • v → LinearMap.adjoint T v = conj μ • v := by
    intro μ v hv
    obtain ⟨hS, hadj⟩ := specNormal_sub T hT μ
    have h1 : v ∈ LinearMap.ker (T - algebraMap ℂ (V →ₗ[ℂ] V) μ) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.algebraMap_end_apply, hv, sub_self]
    rw [hker _ hS, hadj, LinearMap.mem_ker, LinearMap.sub_apply,
      Module.algebraMap_end_apply] at h1
    exact sub_eq_zero.mp h1
  refine ⟨hker T hT, heig, fun a b u v hab hu hv => ?_⟩
  have h1 : ⟪LinearMap.adjoint T u, v⟫_ℂ = ⟪u, T v⟫_ℂ := LinearMap.adjoint_inner_left T v u
  rw [heig a u hu, hv, inner_smul_left, inner_smul_right, Complex.conj_conj] at h1
  have h2 : (a - b) * ⟪u, v⟫_ℂ = 0 := by rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hab)

/-! ### Schur's theorem -/

/-- The entry `(i, j)` of the matrix of `T` in an orthonormal basis `b` is `⟨b_i, T b_j⟩`. -/
theorem toMatrix_orthonormalBasis_apply {ι W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (b : OrthonormalBasis ι ℂ W)
    (T : W →ₗ[ℂ] W) (i j : ι) :
    LinearMap.toMatrix b.toBasis b.toBasis T i j = ⟪b i, T (b j)⟫_ℂ := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply]

/-- The step of Schur's theorem: if `dim W = n`, then `W` has an orthonormal basis
`b_0, ..., b_(n-1)` with `⟨b_i, T b_j⟩ = 0` for `j < i`.

The proof takes a unit eigenvector `u` of `T^*`. Then `T` maps `u^⊥` into itself, and the basis
of `u^⊥` that the induction gives, followed by `u`, is the basis. -/
theorem exists_orthonormalBasis_inner_eq_zero (n : ℕ) :
    ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W],
      Module.finrank ℂ W = n → ∀ T : W →ₗ[ℂ] W, ∃ b : OrthonormalBasis (Fin n) ℂ W,
        ∀ i j, j < i → ⟪b i, T (b j)⟫_ℂ = 0 := by
  induction n with
  | zero =>
    intro W _ _ _ hW _
    exact ⟨(stdOrthonormalBasis ℂ W).reindex (finCongr hW), fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro W _ _ _ hW T
    have : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hW
    have : Fact (Module.finrank ℂ W = n + 1) := ⟨hW⟩
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (LinearMap.adjoint T)
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    set u : W := ((‖v‖ : ℂ))⁻¹ • v with hu_def
    have hu1 : ‖u‖ = 1 := norm_smul_inv_norm hv.2
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, norm_zero] at hu1
      exact zero_ne_one hu1
    have hTu : LinearMap.adjoint T u = c • u := by
      rw [hu_def, map_smul, hv.apply_eq_smul, smul_comm]
    set K : Submodule ℂ W := (ℂ ∙ u)ᗮ
    have hK : Module.finrank ℂ K = n := Submodule.finrank_orthogonal_span_singleton hu0
    have hTK : ∀ w ∈ K, T w ∈ K := by
      intro w hw
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw ⊢
      rw [← LinearMap.adjoint_inner_left, hTu, inner_smul_left, hw, mul_zero]
    obtain ⟨b', hb'⟩ := ih hK (T.restrict hTK)
    have hb'K : ∀ i, ⟪u, (b' i : W)⟫_ℂ = 0 := fun i =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b' i).2
    let e : Fin (n + 1) → W := Fin.lastCases u fun i => (b' i : W)
    have he_last : e (Fin.last n) = u := Fin.lastCases_last
    have he_cast : ∀ i, e i.castSucc = b' i := fun i => Fin.lastCases_castSucc i
    have he : Orthonormal ℂ e := by
      rw [orthonormal_iff_ite]
      intro i j
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rw [he_last, inner_self_eq_norm_sq_to_K, hu1]; simp
        | cast j =>
          rw [he_last, he_cast, hb'K, ite_eq_right (Fin.castSucc_lt_last j).ne']
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [he_last, he_cast, inner_eq_zero_symm.mp (hb'K i),
            ite_eq_right (Fin.castSucc_lt_last i).ne]
        | cast j =>
          rw [he_cast, he_cast, ← Submodule.coe_inner, orthonormal_iff_ite.mp b'.orthonormal]
          simp only [Fin.castSucc_inj]
    have hcard : Fintype.card (Fin (n + 1)) = Module.finrank ℂ W := by rw [Fintype.card_fin, hW]
    let b := (basisOfOrthonormalOfCardEqFinrank he hcard).toOrthonormalBasis
      (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
    have hbe : ∀ i, b i = e i := fun i => by
      change ((basisOfOrthonormalOfCardEqFinrank he hcard).toOrthonormalBasis _ : _ → W) i = e i
      rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
    refine ⟨b, fun i j hij => ?_⟩
    rw [hbe, hbe]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast j =>
        rw [he_last, he_cast]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hTK _ (b' j).2)
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact absurd hij (Fin.castSucc_lt_last i).not_gt
      | cast j =>
        rw [he_cast, he_cast]
        have h := hb' i j (Fin.castSucc_lt_castSucc_iff.mp hij)
        rwa [Submodule.coe_inner] at h

/-- If `⟨b_i, T b_j⟩ = 0` for `j < i`, then the matrix of `T` in `b` is upper triangular. -/
theorem toMatrix_blockTriangular_of_inner {n : ℕ} {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (b : OrthonormalBasis (Fin n) ℂ W) (T : W →ₗ[ℂ] W)
    (h : ∀ i j, j < i → ⟪b i, T (b j)⟫_ℂ = 0) :
    (LinearMap.toMatrix b.toBasis b.toBasis T).BlockTriangular id := fun i j hij => by
  rw [toMatrix_orthonormalBasis_apply]
  exact h i j hij

/-- Let `b` be an orthonormal basis of `C^n`, and let `Q` be the unitary matrix with the columns
`b_j`. Then `A = Q M Q^*`, where `M` is the matrix of `x ↦ Ax` in the basis `b`. -/
theorem eq_mul_toMatrix_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    A = (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis *
      LinearMap.toMatrix b.toBasis b.toBasis (Matrix.toEuclideanLin A) *
      ((EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis)ᴴ := by
  set e := (EuclideanSpace.basisFun ι ℂ).toBasis
  set Q := e.toMatrix b.toBasis
  have hQ : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp
    ((EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b)
  have hflip : Q * b.toBasis.toMatrix e = 1 := e.toMatrix_mul_toMatrix_flip b.toBasis
  have hinv : Qᴴ = b.toBasis.toMatrix e := by
    calc Qᴴ = Qᴴ * (Q * b.toBasis.toMatrix e) := by rw [hflip, Matrix.mul_one]
      _ = b.toBasis.toMatrix e := by rw [← Matrix.mul_assoc, hQ, Matrix.one_mul]
  rw [hinv, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

/-- Let `T` be an operator on a finite-dimensional complex inner product space `V`. Then `V` has
an orthonormal basis in which the matrix of `T` is upper triangular. Every complex square
matrix has a Schur form.

In Lean: the basis is indexed by `Fin (dim V)`, and the matrix form is
`spec_schur_matrix`. -/
@[book "thm:spec-schur"]
theorem spec_schur (T : V →ₗ[ℂ] V) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
      (LinearMap.toMatrix b.toBasis b.toBasis T).BlockTriangular id := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_inner_eq_zero (Module.finrank ℂ V) rfl T
  exact ⟨b, toMatrix_blockTriangular_of_inner b T hb⟩

/-- Every complex square matrix has a Schur form. -/
@[book "thm:spec-schur"]
theorem spec_schur_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ∃ T, SpecSchurForm A T := by
  obtain ⟨b, hb⟩ :=
    exists_orthonormalBasis_inner_eq_zero n finrank_euclideanSpace_fin (Matrix.toEuclideanLin A)
  exact ⟨_, toMatrix_blockTriangular_of_inner b _ hb, _,
    (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b,
    eq_mul_toMatrix_mul_conjTranspose A b⟩

/-! ### The complex spectral theorem -/

/-- A normal upper triangular matrix is diagonal. -/
@[book "lem:spec-triangular-normal"]
theorem spec_triangular_normal {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : T.BlockTriangular id) (hN : SpecNormalMatrix T) : T.IsDiag := by
  have key : ∀ i : Fin n, (∀ k < i, ∀ j, k < j → T k j = 0) → ∀ j, i < j → T i j = 0 := by
    intro i ih j hij
    have h := congrFun (congrFun hN i) i
    have e1 : (Tᴴ * T) i i = ((∑ k, ‖T k i‖ ^ 2 : ℝ) : ℂ) := by
      simp [Matrix.mul_apply, Complex.conj_mul']
    have e2 : (T * Tᴴ) i i = ((∑ k, ‖T i k‖ ^ 2 : ℝ) : ℂ) := by
      simp [Matrix.mul_apply, Complex.mul_conj']
    rw [e1, e2, Complex.ofReal_inj] at h
    have hl : ∑ k, ‖T k i‖ ^ 2 = ‖T i i‖ ^ 2 := by
      refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun hi => absurd (Finset.mem_univ i) hi)
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [ih k hk i hk, norm_zero, sq, mul_zero]
      · rw [hT hk, norm_zero, sq, mul_zero]
    have hr := (Finset.add_sum_erase Finset.univ (fun k => ‖T i k‖ ^ 2) (Finset.mem_univ i)).symm
    have h0 : ∑ k ∈ Finset.univ.erase i, ‖T i k‖ ^ 2 = 0 := by linarith
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖T i k‖)).mp h0 j
      (Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hj)
  have upper : ∀ i j, i < j → T i j = 0 := fun i =>
    WellFoundedLT.induction (motive := fun i => ∀ j, i < j → T i j = 0) i key
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact upper i j h
  · exact hT h

/-- The matrix of the adjoint in an orthonormal basis is the conjugate transpose. -/
theorem toMatrix_adjoint_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ V) (T : V →ₗ[ℂ] V) :
    LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.adjoint T) =
      (LinearMap.toMatrix b.toBasis b.toBasis T)ᴴ := by
  ext i j
  rw [Matrix.conjTranspose_apply, toMatrix_orthonormalBasis_apply,
    toMatrix_orthonormalBasis_apply, LinearMap.adjoint_inner_right, RCLike.star_def,
    inner_conj_symm]

/-- A normal operator on a space of dimension `n` has an orthonormal basis in which its matrix
is diagonal. -/
theorem exists_orthonormalBasis_isDiag {n : ℕ} (hn : Module.finrank ℂ V = n) (T : V →ₗ[ℂ] V)
    (hT : SpecNormal T) : ∃ b : OrthonormalBasis (Fin n) ℂ V,
      (LinearMap.toMatrix b.toBasis b.toBasis T).IsDiag := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_inner_eq_zero n hn T
  refine ⟨b, spec_triangular_normal _ (toMatrix_blockTriangular_of_inner b T hb) ?_⟩
  change _ * _ = _ * _
  rw [← toMatrix_adjoint_orthonormalBasis, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul,
    hT]

/-- Let `T` be an operator on a finite-dimensional complex inner product space `V`. The
following are equivalent:

1. `T` is normal;
2. `V` has an orthonormal basis of eigenvectors of `T`;
3. the matrix of `T` in some orthonormal basis is diagonal.

For matrices: `A` is normal if and only if `A = UDU^*` with `U` unitary and `D` diagonal.

In Lean: the bases are indexed by `Fin (dim V)`, and the matrix form is
`spec_complex_matrix`. -/
@[book "thm:spec-complex"]
theorem spec_complex (T : V →ₗ[ℂ] V) :
    List.TFAE [SpecNormal T,
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V, ∀ i, ∃ μ : ℂ, T (b i) = μ • b i,
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
        (LinearMap.toMatrix b.toBasis b.toBasis T).IsDiag] := by
  tfae_have 1 → 3 := exists_orthonormalBasis_isDiag rfl T
  tfae_have 3 → 2 := by
    rintro ⟨b, hb⟩
    refine ⟨b, fun j => ⟨LinearMap.toMatrix b.toBasis b.toBasis T j j, ?_⟩⟩
    rw [← b.sum_repr' (T (b j)), Finset.sum_eq_single j, toMatrix_orthonormalBasis_apply]
    · intro i _ hij
      rw [← toMatrix_orthonormalBasis_apply, hb hij, zero_smul]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  tfae_have 2 → 1 := by
    rintro ⟨b, hb⟩
    choose μ hμ using hb
    have hadj : ∀ i, LinearMap.adjoint T (b i) = conj (μ i) • b i := by
      intro i
      refine InnerProductSpace.ext_inner_left_basis b.toBasis fun j => ?_
      rw [OrthonormalBasis.coe_toBasis, LinearMap.adjoint_inner_right, hμ, inner_smul_left,
        inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
      by_cases hij : j = i
      · rw [hij, ite_eq_left rfl]
      · rw [ite_eq_right hij, mul_zero, mul_zero]
    refine b.toBasis.ext fun i => ?_
    rw [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, mul_apply_eq_comp, hμ, map_smul,
      hadj, map_smul, hμ, smul_smul, smul_smul, mul_comm]
  tfae_finish

/-- A complex square matrix `A` is normal if and only if `A = UDU^*` with `U` unitary and `D`
diagonal. -/
@[book "thm:spec-complex"]
theorem spec_complex_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    SpecNormalMatrix A ↔ ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ d : Fin n → ℂ,
      A = U * Matrix.diagonal d * Uᴴ := by
  constructor
  · intro hA
    have hT : SpecNormal (Matrix.toEuclideanLin A) := by
      unfold SpecNormal
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Module.End.mul_eq_comp,
        Module.End.mul_eq_comp, ← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same]
      exact congrArg _ hA
    obtain ⟨b, hb⟩ := exists_orthonormalBasis_isDiag finrank_euclideanSpace_fin _ hT
    refine ⟨_, (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b,
      (LinearMap.toMatrix b.toBasis b.toBasis (Matrix.toEuclideanLin A)).diag, ?_⟩
    rw [hb.diagonal_diag]
    exact eq_mul_toMatrix_mul_conjTranspose A b
  · rintro ⟨U, hU, d, rfl⟩
    have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hc : (Matrix.diagonal d)ᴴ * Matrix.diagonal d =
        Matrix.diagonal d * (Matrix.diagonal d)ᴴ := by
      simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, mul_comm]
    unfold SpecNormalMatrix
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hU1,
      Matrix.one_mul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc]

/-! ### Positive operators and square roots -/

/-- An operator `T` on a finite-dimensional inner product space is positive when `T` is
self-adjoint and `⟨v, Tv⟩ ≥ 0` for every vector `v`.

In Lean: since `⟨v, Tv⟩` is real for a self-adjoint `T`, `⟨v, Tv⟩ ≥ 0` says that its real part
is not negative. By `specPositive_iff`, this is Mathlib's `LinearMap.IsPositive`. -/
@[book "def:spec-positive-operator"]
def SpecPositive (T : V →ₗ[ℂ] V) : Prop :=
  CipSelfAdjoint T ∧ ∀ v : V, 0 ≤ (⟪v, T v⟫_ℂ).re

/-- The operator `T` is positive definite when it is positive and `⟨v, Tv⟩ > 0` for every
`v ≠ 0`. -/
@[book "def:spec-positive-operator"]
def SpecPositiveDefinite (T : V →ₗ[ℂ] V) : Prop :=
  SpecPositive T ∧ ∀ v : V, v ≠ 0 → 0 < (⟪v, T v⟫_ℂ).re

omit [FiniteDimensional ℂ V] in
/-- A positive operator is a positive operator in the sense of Mathlib. -/
theorem specPositive_iff (T : V →ₗ[ℂ] V) : SpecPositive T ↔ T.IsPositive := by
  refine and_congr Iff.rfl (forall_congr' fun v => ?_)
  rw [← inner_re_symm (𝕜 := ℂ)]
  rfl

/-- A square root of an operator `T` is an operator `R` with `R^2 = T`. -/
@[book "def:spec-square-root"]
def SpecSquareRoot (R T : V →ₗ[ℂ] V) : Prop :=
  R ^ 2 = T

/-- Let `T` be a self-adjoint operator on a finite-dimensional inner product space `V`. The
following are equivalent:

1. `T` is positive;
2. every eigenvalue of `T` is at least `0`;
3. `T` has a positive square root;
4. `T = R^* R` for some operator `R` on `V`.

In Lean: three of the steps. If `T` is positive, then each eigenvalue is real and at least `0`.
If `T` has a positive square root `R`, then `T = R^* R`. Each `R^* R` is positive. The steps
from 2 to 1 and from 1 to 3, and the uniqueness of the positive square root, are not stated
here. -/
@[book "thm:spec-square-root"]
theorem spec_square_root (T : V →ₗ[ℂ] V) :
    (SpecPositive T → ∀ μ : ℂ, Module.End.HasEigenvalue T μ → μ.im = 0 ∧ 0 ≤ μ.re) ∧
    (∀ R : V →ₗ[ℂ] V, SpecPositive R → SpecSquareRoot R T → T = LinearMap.adjoint R * R) ∧
    ∀ R : V →ₗ[ℂ] V, SpecPositive (LinearMap.adjoint R * R) := by
  refine ⟨fun hT μ hμ => ?_, fun R hR hRT => ?_, fun R => ?_⟩
  · have him := (cip_self_adjoint_real T).1 hT.1 |>.2.1 μ hμ
    refine ⟨him, ?_⟩
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have h0 := hT.2 v
    rw [hv.apply_eq_smul, inner_smul_right, inner_self_eq_norm_sq_to_K] at h0
    have hpos : 0 < ‖v‖ ^ 2 := by
      have := norm_pos_iff.mpr hv.2
      positivity
    change 0 ≤ (μ * ((‖v‖ : ℂ)) ^ 2).re at h0
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal] at h0
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hpos
    linarith
  · have hR' := (specPositive_iff R).mp hR
    rw [hR'.adjoint_eq, ← hRT, sq]
  · rw [specPositive_iff]
    exact LinearMap.isPositive_adjoint_comp_self R

/-! ### Polar decompositions -/

/-- A polar decomposition of an operator `T` on a finite-dimensional inner product space is a
factorization `T = UP` with `U` unitary and `P` positive. -/
@[book "def:spec-polar"]
def SpecPolar (T U P : V →ₗ[ℂ] V) : Prop :=
  CipUnitary U ∧ SpecPositive P ∧ T = U * P

end Math3.A2
