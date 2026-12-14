/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Math3.A1.Ch03Matrices
import Math3.A1.Ch04Spaces

/-!
# A1 Chapter 6: Linear maps

This module states and proves the results of Chapter 6 of the volume A1.

* `IsLinear K T` says that a function `T : V → W` keeps sums and scalar multiples. Such a
  function is a Mathlib `LinearMap`, and from then on the module works with `V →ₗ[K] W`.
* `kernel T` and `image T` are the sets of the book. They are the carriers of `LinearMap.ker T`
  and `LinearMap.range T`, so they are subspaces, and `T` is injective when the kernel is `{0}`.
* `nullity T` and `rankOf T` are the dimensions of the kernel and the image. The rank-nullity
  theorem says that they add up to the dimension of `V`.
* `matrixOf T` is the matrix of a linear map `Kⁿ → Kᵐ`, column by column, and it equals
  `LinearMap.toMatrix' T`. `matrixIn b c T` is the matrix in the bases `b` and `c`, and it equals
  `LinearMap.toMatrix b c T`. The matrix of a composition is the product.
* `changeOfBasis b b'` holds the coordinates of the new basis `b'` in the old basis `b`. The
  matrices of one operator in two bases are similar, and `Similar` is an equivalence relation
  that keeps the trace and the rank.
* `IsIsomorphism T` says that `T` is bijective. Spaces of finite dimension are isomorphic exactly
  when they have the same dimension. The invertible matrix theorem lists seven equivalent
  statements for a square matrix.
* `homog v` gives homogeneous coordinates, and `affineMatrix A t` is the matrix of the affine map
  `v ↦ A v + t`. In Lean the extra coordinate has the index `Sum.inr ()`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Matrix Module

namespace Math3.A1

section Maps

variable {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]

/-! ### Linear maps -/

variable (K) in
/-- A map `T : V → W` between vector spaces is linear when `T (u + v) = T u + T v` and
`T (c v) = c T v` for all vectors `u`, `v` of `V` and all scalars `c`. -/
@[book "def:linear-map"]
def IsLinear (T : V → W) : Prop :=
  (∀ u v, T (u + v) = T u + T v) ∧ ∀ (c : K) v, T (c • v) = c • T v

/-- The linear maps of the book are the maps of Mathlib's `IsLinearMap`. -/
theorem isLinear_iff_isLinearMap (T : V → W) : IsLinear K T ↔ IsLinearMap K T :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.map_add, h.map_smul⟩⟩

/-- Each Mathlib `LinearMap` is linear in the sense of the book. -/
theorem isLinear_linearMap (T : V →ₗ[K] W) : IsLinear K T :=
  ⟨T.map_add, T.map_smul⟩

/-- A linear function, seen as a Mathlib `LinearMap`. -/
def IsLinear.toLinearMap {T : V → W} (h : IsLinear K T) : V →ₗ[K] W where
  toFun := T
  map_add' := h.1
  map_smul' := h.2

/-- A linear map sends `0` to `0` and `-v` to `-T v`, and it sends each linear combination
`c₁ v₁ + ⋯ + cₙ vₙ` to the combination `c₁ T v₁ + ⋯ + cₙ T vₙ` with the same weights. -/
@[book "prop:linear-map-rules"]
theorem IsLinear.rules {T : V → W} (h : IsLinear K T) :
    T 0 = 0 ∧ (∀ v, T (-v) = -T v) ∧
      ∀ (n : ℕ) (c : Fin n → K) (v : Fin n → V), T (∑ i, c i • v i) = ∑ i, c i • T (v i) := by
  refine ⟨h.toLinearMap.map_zero, h.toLinearMap.map_neg, fun n c v => ?_⟩
  change h.toLinearMap (∑ i, c i • v i) = ∑ i, c i • h.toLinearMap (v i)
  simp only [map_sum, map_smul]

/-- If `T : V → W` and `S : W → U` are linear, then so is `S ∘ T`. -/
@[book "prop:composition-linear"]
theorem IsLinear.comp {S : W → U} {T : V → W} (hS : IsLinear K S) (hT : IsLinear K T) :
    IsLinear K (S ∘ T) :=
  ⟨fun u v => by simp only [Function.comp_apply, hT.1, hS.1],
    fun c v => by simp only [Function.comp_apply, hT.2, hS.2]⟩

/-- A linear map is fixed by the images of a basis: for a basis `v₁, …, vₙ` of `V` and any
vectors `w₁, …, wₙ` of `W` there is exactly one linear map `T` with `T vᵢ = wᵢ` for each `i`. -/
@[book "prop:map-from-basis"]
theorem existsUnique_linearMap_basis {n : ℕ} (b : Basis (Fin n) K V) (w : Fin n → W) :
    ∃! T : V →ₗ[K] W, ∀ i, T (b i) = w i :=
  ⟨b.constr K w, fun i => b.constr_basis K w i,
    fun T hT => b.ext fun i => by rw [hT, b.constr_basis]⟩

/-! ### Kernel and image -/

/-- The kernel of a linear map `T : V → W` is the set of the vectors `v` of `V` with `T v = 0`. -/
@[book "def:kernel"]
def kernel (T : V →ₗ[K] W) : Set V :=
  {v | T v = 0}

/-- The kernel of the book is Mathlib's `LinearMap.ker`. -/
theorem kernel_eq_ker (T : V →ₗ[K] W) : kernel T = (LinearMap.ker T : Set V) := by
  ext v
  simp [kernel]

/-- The image of a linear map `T : V → W` is the set of the vectors `T v` for `v` in `V`. -/
@[book "def:image"]
def image (T : V →ₗ[K] W) : Set W :=
  {w | ∃ v, T v = w}

/-- The image of the book is Mathlib's `LinearMap.range`. -/
theorem image_eq_range (T : V →ₗ[K] W) : image T = (LinearMap.range T : Set W) := by
  ext w
  simp [image]

/-- The kernel of a linear map `T : V → W` is a subspace of `V`, and its image is a subspace
of `W`. -/
@[book "prop:kernel-image-subspaces"]
theorem isSubspace_kernel_image (T : V →ₗ[K] W) :
    IsSubspace K (kernel T) ∧ IsSubspace K (image T) :=
  ⟨⟨LinearMap.ker T, (kernel_eq_ker T).symm⟩, ⟨LinearMap.range T, (image_eq_range T).symm⟩⟩

/-- A linear map is injective exactly when its kernel is `{0}`. -/
@[book "prop:kernel-injective"]
theorem injective_iff_kernel_eq (T : V →ₗ[K] W) :
    Function.Injective T ↔ kernel T = {0} := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h
    ext v
    simp only [kernel, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨h v, fun hv => hv ▸ T.map_zero⟩
  · intro h v hv
    have hk : v ∈ kernel T := hv
    rw [h] at hk
    exact hk

/-- If `T v₀ = w`, then the solutions of `T v = w` are the vectors `v₀ + k` with `k` in the
kernel: `T v = w` exactly when `v - v₀` lies in the kernel. -/
@[book "prop:fibers"]
theorem apply_eq_iff_sub_mem_kernel (T : V →ₗ[K] W) {v₀ : V} {w : W} (h : T v₀ = w) (v : V) :
    T v = w ↔ v - v₀ ∈ kernel T := by
  simp only [kernel, Set.mem_ofPred_eq, map_sub, h, sub_eq_zero]

/-! ### Rank and nullity -/

/-- The rank of a linear map is the dimension of its image. -/
@[book "def:rank-of-map"]
noncomputable def rankOf (T : V →ₗ[K] W) : ℕ :=
  finrank K (LinearMap.range T)

/-- The nullity of a linear map is the dimension of its kernel. -/
@[book "def:nullity"]
noncomputable def nullity (T : V →ₗ[K] W) : ℕ :=
  finrank K (LinearMap.ker T)

/-- The rank-nullity theorem: for a linear map `T : V → W` with `V` of finite dimension,
`dim V = dim ker T + dim range T`.

The proof is Mathlib's `LinearMap.finrank_range_add_finrank_ker`. For the map of a matrix this is
the theorem `Math3.A1.rank_add_finrank_ker` of Chapter 2. -/
@[book "thm:rank-nullity-maps"]
theorem finrank_eq_finrank_ker_add_finrank_range [FiniteDimensional K V] (T : V →ₗ[K] W) :
    finrank K V = nullity T + rankOf T := by
  rw [nullity, rankOf, add_comm, LinearMap.finrank_range_add_finrank_ker]

/-- For a linear map `T : V → W` between spaces of finite dimension: if `T` is injective, then
`dim V ≤ dim W`, and if `T` is surjective, then `dim W ≤ dim V`. -/
@[book "cor:dimension-bounds"]
theorem finrank_le_of_injective_of_surjective [FiniteDimensional K V] [FiniteDimensional K W]
    (T : V →ₗ[K] W) :
    (Function.Injective T → finrank K V ≤ finrank K W) ∧
      (Function.Surjective T → finrank K W ≤ finrank K V) := by
  refine ⟨fun h => LinearMap.finrank_le_finrank_of_injective h, fun h => ?_⟩
  have hr := LinearMap.finrank_range_le T
  rwa [LinearMap.range_eq_top.mpr h, finrank_top] at hr

/-- A linear map between two spaces of the same finite dimension is injective exactly when it
is surjective. In particular this holds for each linear map of a finite-dimensional space to
itself. -/
@[book "cor:injective-iff-surjective"]
theorem injective_iff_surjective_of_finrank_eq [FiniteDimensional K V] [FiniteDimensional K W]
    (T : V →ₗ[K] W) (h : finrank K V = finrank K W) :
    Function.Injective T ↔ Function.Surjective T :=
  LinearMap.injective_iff_surjective_of_finrank_eq_finrank h

/-! ### The matrix of a linear map -/

variable {m n p : ℕ}

/-- The matrix of a linear map `T : Kⁿ → Kᵐ`: its column `j` is the image `T eⱼ` of the
standard unit vector `eⱼ`. -/
def matrixOf (T : (Fin n → K) →ₗ[K] (Fin m → K)) : Matrix (Fin m) (Fin n) K :=
  fun i j => T (Pi.single j 1) i

/-- The matrix of the book is Mathlib's `LinearMap.toMatrix'`. -/
theorem matrixOf_eq_toMatrix' (T : (Fin n → K) →ₗ[K] (Fin m → K)) :
    matrixOf T = LinearMap.toMatrix' T := by
  ext i j
  rw [LinearMap.toMatrix'_apply, matrixOf]

/-- Each linear map `T : Kⁿ → Kᵐ` is the multiplication by exactly one `m × n` matrix, the
matrix whose columns are the images of the standard unit vectors. -/
@[book "thm:matrix-of-map"]
theorem matrixOf_spec (T : (Fin n → K) →ₗ[K] (Fin m → K)) :
    (∀ x, T x = matrixOf T *ᵥ x) ∧
      ∀ A : Matrix (Fin m) (Fin n) K, (∀ x, T x = A *ᵥ x) → A = matrixOf T := by
  refine ⟨fun x => ?_, fun A hA => ?_⟩
  · rw [matrixOf_eq_toMatrix', ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  · have hT : Matrix.toLin' A = T := LinearMap.ext fun x => by rw [Matrix.toLin'_apply, hA]
    rw [matrixOf_eq_toMatrix', ← hT, LinearMap.toMatrix'_toLin']

/-- The matrix of a linear map `T : V → W` in a basis `b` of `V` and a basis `c` of `W`: its
column `j` holds the coordinates of `T (b j)` in the basis `c`. -/
@[book "def:matrix-of-map"]
noncomputable def matrixIn (b : Basis (Fin n) K V) (c : Basis (Fin m) K W) (T : V →ₗ[K] W) :
    Matrix (Fin m) (Fin n) K :=
  fun i j => c.repr (T (b j)) i

/-- The matrix of the book is Mathlib's `LinearMap.toMatrix`. -/
theorem matrixIn_eq_toMatrix (b : Basis (Fin n) K V) (c : Basis (Fin m) K W) (T : V →ₗ[K] W) :
    matrixIn b c T = LinearMap.toMatrix b c T := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  rfl

/-- The coordinates of `T v` are the matrix of `T` times the coordinates of `v`:
`[T v]_c = M [v]_b`. -/
@[book "prop:matrix-coordinates"]
theorem repr_apply_eq_mulVec (b : Basis (Fin n) K V) (c : Basis (Fin m) K W) (T : V →ₗ[K] W)
    (v : V) : ⇑(c.repr (T v)) = matrixIn b c T *ᵥ ⇑(b.repr v) := by
  rw [matrixIn_eq_toMatrix, LinearMap.toMatrix_mulVec_repr]

/-- The matrix of a composition is the product of the matrices: for bases `b`, `c`, `d` of `V`,
`W`, `U`, the matrix of `S ∘ T` is the matrix of `S` times the matrix of `T`. -/
@[book "thm:composition-matrix"]
theorem matrixIn_comp (b : Basis (Fin n) K V) (c : Basis (Fin m) K W) (d : Basis (Fin p) K U)
    (S : W →ₗ[K] U) (T : V →ₗ[K] W) :
    matrixIn b d (S ∘ₗ T) = matrixIn c d S * matrixIn b c T := by
  simp only [matrixIn_eq_toMatrix, LinearMap.toMatrix_comp b c d]

/-! ### Change of basis -/

/-- The change of basis matrix from the old basis `b` to the new basis `b'`: its column `j`
holds the coordinates of the new vector `b' j` in the old basis. -/
@[book "def:change-of-basis-matrix"]
noncomputable def changeOfBasis (b b' : Basis (Fin n) K V) : Matrix (Fin n) (Fin n) K :=
  fun i j => b.repr (b' j) i

/-- The change of basis matrix of the book is Mathlib's `Basis.toMatrix`. -/
theorem changeOfBasis_eq_toMatrix (b b' : Basis (Fin n) K V) :
    changeOfBasis b b' = b.toMatrix b' := by
  ext i j
  rw [Basis.toMatrix_apply]
  rfl

/-- The change of basis matrix `P` turns new coordinates into old ones, `[v]_b = P [v]_b'`, and
it is invertible, with the change of basis matrix back as its inverse. -/
@[book "prop:change-of-coordinates"]
theorem changeOfBasis_spec (b b' : Basis (Fin n) K V) (v : V) :
    ⇑(b.repr v) = changeOfBasis b b' *ᵥ ⇑(b'.repr v) ∧
      changeOfBasis b b' * changeOfBasis b' b = 1 := by
  refine ⟨?_, ?_⟩
  · have h := repr_apply_eq_mulVec b' b LinearMap.id v
    have hm : matrixIn b' b (LinearMap.id : V →ₗ[K] V) = changeOfBasis b b' := by
      ext i j
      rfl
    rw [hm] at h
    exact h
  · rw [changeOfBasis_eq_toMatrix, changeOfBasis_eq_toMatrix, Basis.toMatrix_mul_toMatrix_flip]

/-- The change of basis theorem: if `A` is the matrix of an operator `T` in the basis `b` and
`P` is the change of basis matrix to the basis `b'`, then the matrix of `T` in `b'` is
`P⁻¹ A P`. -/
@[book "thm:change-of-basis"]
theorem matrixIn_changeOfBasis (b b' : Basis (Fin n) K V) (T : V →ₗ[K] V) :
    matrixIn b' b' T = (changeOfBasis b b')⁻¹ * matrixIn b b T * changeOfBasis b b' := by
  have hinv : (changeOfBasis b b')⁻¹ = changeOfBasis b' b := by
    rw [changeOfBasis_eq_toMatrix, changeOfBasis_eq_toMatrix]
    exact Matrix.inv_eq_left_inv (b'.toMatrix_mul_toMatrix_flip b)
  rw [hinv, changeOfBasis_eq_toMatrix, changeOfBasis_eq_toMatrix, matrixIn_eq_toMatrix,
    matrixIn_eq_toMatrix, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]

/-- Two square matrices `A` and `B` are similar when `B = P⁻¹ A P` for an invertible
matrix `P`. -/
@[book "def:similar"]
def Similar (A B : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) K, IsUnit P ∧ B = P⁻¹ * A * P

/-- Similarity is an equivalence relation: each matrix is similar to itself, if `A` is similar
to `B` then `B` is similar to `A`, and if `A` is similar to `B` and `B` to `C`, then `A` is
similar to `C`. -/
@[book "prop:similar-equivalence"]
theorem similar_equivalence : Equivalence (Similar (K := K) (n := n)) where
  refl A := ⟨1, isUnit_one, by simp⟩
  symm := by
    rintro A B ⟨P, hP, rfl⟩
    have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    refine ⟨P⁻¹, (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det P hd), ?_⟩
    rw [Matrix.nonsing_inv_nonsing_inv P hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv P hd, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hd,
      Matrix.mul_one]
  trans := by
    rintro A B C ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    refine ⟨P * Q, hP.mul hQ, ?_⟩
    rw [Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]

/-- Similar matrices have the same trace and the same rank. -/
@[book "prop:similar-trace"]
theorem Similar.trace_rank_eq {A B : Matrix (Fin n) (Fin n) K} (h : Similar A B) :
    B.trace = A.trace ∧ B.rank = A.rank := by
  obtain ⟨P, hP, rfl⟩ := h
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  constructor
  · rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hd,
      Matrix.mul_one]
  · rw [Matrix.rank_mul_eq_left_of_isUnit_det P _ hd,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det P hd)]

/-! ### Isomorphisms -/

/-- An isomorphism is a linear map `T : V → W` that is a bijection: each `w` of `W` is `T v` for
exactly one `v` of `V`. -/
@[book "def:isomorphism"]
def IsIsomorphism (T : V →ₗ[K] W) : Prop :=
  Function.Bijective T

/-- The inverse of an isomorphism is linear: there is a linear map `S : W → V` with
`S ∘ T = I` and `T ∘ S = I`. -/
@[book "prop:inverse-linear"]
theorem IsIsomorphism.exists_inverse {T : V →ₗ[K] W} (h : IsIsomorphism T) :
    ∃ S : W →ₗ[K] V, S ∘ₗ T = LinearMap.id ∧ T ∘ₗ S = LinearMap.id := by
  let e := LinearEquiv.ofBijective T h
  refine ⟨e.symm.toLinearMap, LinearMap.ext fun v => ?_, LinearMap.ext fun w => ?_⟩
  · exact e.symm_apply_apply v
  · exact e.apply_symm_apply w

/-- Two vector spaces of finite dimension are isomorphic exactly when they have the same
dimension. -/
@[book "thm:isomorphic-iff-dimension"]
theorem exists_isomorphism_iff [FiniteDimensional K V] [FiniteDimensional K W] :
    (∃ T : V →ₗ[K] W, IsIsomorphism T) ↔ finrank K V = finrank K W := by
  rw [← FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq]
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨LinearEquiv.ofBijective T hT⟩
  · rintro ⟨e⟩
    exact ⟨e.toLinearMap, e.bijective⟩

end Maps

/-! ### The invertible matrix theorem -/

section Invertible

variable {K : Type*} [Field K] [DecidableEq K] {n : ℕ}

/-- The invertible matrix theorem: for an `n × n` matrix `A` these statements are equivalent.
`A` is invertible; `A x = 0` has only the solution `x = 0`; the columns of `A` are linearly
independent; the columns of `A` span `Kⁿ`; the rank of `A` is `n`; the reduced echelon form of
`A` is `I`; `A` is a product of elementary matrices. -/
@[book "thm:invertible-matrix"]
theorem invertible_matrix_tfae (A : Matrix (Fin n) (Fin n) K) :
    [IsUnit A, ∀ x, A *ᵥ x = 0 → x = 0, LinearIndependent K A.col,
      Submodule.span K (Set.range A.col) = ⊤, A.rank = n, rref A = 1,
      ∃ l : List (RowOp n K), A = (l.map RowOp.toMatrix).prod].TFAE := by
  have h0 := invertible_tfae A
  have hsurj : Submodule.span K (Set.range A.col) = ⊤ ↔ IsUnit A := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top, ← Matrix.mulVec_surjective_iff_isUnit]
    rfl
  tfae_have 1 ↔ 2 := h0.out 1 2
  tfae_have 1 ↔ 6 := h0.out 1 3
  tfae_have 1 ↔ 7 := h0.out 1 4
  tfae_have 1 ↔ 3 := Matrix.linearIndependent_col_iff_isUnit.symm
  tfae_have 1 ↔ 4 := hsurj.symm
  tfae_have 4 ↔ 5 := by
    rw [Matrix.rank, ← Matrix.range_mulVecLin]
    constructor
    · intro h
      rw [h, finrank_top, Module.finrank_fin_fun]
    · intro h
      apply Submodule.eq_top_of_finrank_eq
      rw [h, Module.finrank_fin_fun]
  tfae_finish

end Invertible

/-! ### Homogeneous coordinates -/

section Graphics

variable {K : Type*} [Field K] {n : ℕ}

/-- Homogeneous coordinates: the point `v` of `Kⁿ` gets one more coordinate, equal to `1`. In Lean
the new coordinate has the index `Sum.inr ()`. -/
@[book "def:homogeneous-coordinates"]
def homog (v : Fin n → K) : Fin n ⊕ Unit → K :=
  Sum.elim v fun _ => 1

/-- The `(n + 1) × (n + 1)` matrix of the affine map `v ↦ A v + t`: the matrix `A` in the top left
corner, the vector `t` in the last column, and the last row `(0, …, 0, 1)`. -/
def affineMatrix (A : Matrix (Fin n) (Fin n) K) (t : Fin n → K) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) K :=
  Matrix.fromBlocks A (Matrix.of fun i _ => t i) 0 1

/-- In homogeneous coordinates the affine map `v ↦ A v + t` is the multiplication by its matrix,
and the matrix of the composition of two affine maps is the product of their matrices. -/
@[book "prop:affine-matrix"]
theorem affineMatrix_spec (A B : Matrix (Fin n) (Fin n) K) (t s v : Fin n → K) :
    affineMatrix A t *ᵥ homog v = homog (A *ᵥ v + t) ∧
      affineMatrix A t * affineMatrix B s = affineMatrix (A * B) (A *ᵥ s + t) := by
  constructor
  · rw [affineMatrix, homog, Matrix.fromBlocks_mulVec]
    ext (i | i)
    · simp [homog, Matrix.mulVec, dotProduct]
    · simp [homog]
  · rw [affineMatrix, affineMatrix, affineMatrix, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · ext i j
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · simp
    · simp

end Graphics

/-! ### Exercises

The exercises of the chapter with a Lean mark are proved here as untagged lemmas. -/

section Exercises

variable {K : Type*} [Field K] {m n p : ℕ}

/-- Exercise: the rank of a product is at most the rank of each factor. -/
theorem rank_mul_le_min (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) :
    (A * B).rank ≤ min A.rank B.rank :=
  Matrix.rank_mul_le A B

/-- Exercise (Sylvester's inequality): `rank A + rank B - n ≤ rank (A B)` for an `m × n`
matrix `A` and an `n × p` matrix `B`, written without subtraction. -/
theorem sylvester_rank (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) :
    A.rank + B.rank ≤ (A * B).rank + n := by
  simpa using Matrix.rank_mul_ge A B

variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Exercise: if `S T v = λ v` with `λ ≠ 0` and `v ≠ 0`, then `T v ≠ 0` and `T S (T v) = λ T v`.
So `S T` and `T S` have the same nonzero eigenvalues. -/
theorem comp_eigen_swap (S : W →ₗ[K] V) (T : V →ₗ[K] W) {c : K} (hc : c ≠ 0) {v : V}
    (hv : v ≠ 0) (h : S (T v) = c • v) : T v ≠ 0 ∧ T (S (T v)) = c • T v := by
  refine ⟨fun h0 => ?_, by rw [h, map_smul]⟩
  rw [h0, map_zero] at h
  exact hv ((smul_eq_zero.mp h.symm).resolve_left hc)

end Exercises

end Math3.A1
