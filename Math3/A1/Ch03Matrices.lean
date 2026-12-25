/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Matrix.Block
import Math3.A1.Ch02Systems

/-!
# A1 Chapter 3: Matrices

This module states and proves the results of Chapter 3 of the volume A1. An `m × n` matrix over a
field `K` is `A : Matrix (Fin m) (Fin n) K`, and its map is `x ↦ A *ᵥ x`.

* The product: the column `j` of `A * B` is `A` times the column `j` of `B`, and the product is
  the composition of the maps. The rules of the product are those of Mathlib.
* Inverses: `IsInverse A B` says `A * B = 1` and `B * A = 1`. For square matrices one side is
  enough.
* Elementary matrices are the matrices `RowOp.toMatrix` of Chapter 2. `invertible_tfae` gives
  four equivalent forms of invertibility, one of them a product of elementary matrices.
* The transpose and symmetric matrices, and the product by blocks.
* `IsLU A L U` is an LU factorization. `exists_isLU` builds one by elimination when no pivot is
  zero, and `isLU_unique` shows that it is unique for an invertible matrix.
* Permutation matrices, and the powers of the adjacency matrix of a graph, which count walks.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Matrix Finset

namespace Math3.A1

variable {K : Type*} [Field K] {m n p q : ℕ}

/-! ### Matrices as maps -/

/-- An `m × n` matrix of the book is a table of real numbers with `m` rows and `n` columns: a
function from `Fin m × Fin n` to `ℝ`, in Mathlib's type `Matrix`. The type `Mat m n` is the set
`ℝ^{m×n}` of the book. -/
@[book "def:matrix"]
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

/-- Two matrices of the same size are equal when they have the same entry in each place. A
matrix is also fixed by its map: if `A x = B x` for each `x`, then `A = B`, because the column `j`
is the image of `e_j`. -/
theorem matrix_eq_iff {A B : Matrix (Fin m) (Fin n) K} :
    (A = B ↔ ∀ i j, A i j = B i j) ∧ (A = B ↔ ∀ x, A *ᵥ x = B *ᵥ x) := by
  refine ⟨⟨fun h _ _ => h ▸ rfl, fun h => Matrix.ext h⟩, ⟨fun h _ => h ▸ rfl, fun h => ?_⟩⟩
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec, dotProduct, Pi.single_apply] using this

/-- The column `j` of `A` is `A e_j`, the image of the standard unit vector `e_j`. -/
theorem mulVec_single_one' (A : Matrix (Fin m) (Fin n) K) (j : Fin n) :
    A *ᵥ Pi.single j 1 = fun i => A i j := by
  ext i
  simp [mulVec, dotProduct, Pi.single_apply]

/-! ### The product -/

/-- The matrix product of the book: `A B` is the matrix with the columns `A b_1, ..., A b_p`, where
`b_j` is the column `j` of `B`. -/
@[book "def:matrix-product"]
def matMul (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) :
    Matrix (Fin m) (Fin p) K :=
  Matrix.of fun i j => (A *ᵥ fun k => B k j) i

/-- The product of the book is the product `A * B` of Mathlib. -/
theorem matMul_eq (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) :
    matMul A B = A * B := by
  ext i j
  simp [matMul, Matrix.mul_apply, mulVec, dotProduct]

/-- The column `j` of `A B` is `A b_j`, and its entry `(i, j)` is `∑ k, a_ik b_kj`. -/
theorem mul_col_eq_mulVec (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K)
    (j : Fin p) :
    (fun i => (A * B) i j) = A *ᵥ (fun k => B k j) ∧
      ∀ i, (A * B) i j = ∑ k, A i k * B k j := by
  refine ⟨?_, fun i => Matrix.mul_apply⟩
  ext i
  simp [Matrix.mul_apply, mulVec, dotProduct]

/-- For each `x`, `(A B) x = A (B x)`: the map of `A B` is the map of `B` followed by the map of
`A`. -/
@[book "thm:product-composition"]
theorem mul_mulVec_eq (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K)
    (x : Fin p → K) :
    (A * B) *ᵥ x = A *ᵥ (B *ᵥ x) ∧ (A * B).mulVecLin = A.mulVecLin ∘ₗ B.mulVecLin :=
  ⟨(mulVec_mulVec x A B).symm, LinearMap.ext fun y => (mulVec_mulVec y A B).symm⟩

/-- The identity matrix `I_n` of the book has the entries 1 on the diagonal and 0 elsewhere. -/
@[book "def:identity-matrix"]
def identityMat (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i = j then 1 else 0

/-- The identity matrix of the book is the matrix `1` of Mathlib. -/
theorem identityMat_eq (n : ℕ) : (identityMat n : Matrix (Fin n) (Fin n) K) = 1 := by
  ext i j
  simp [identityMat, Matrix.one_apply]

/-- The identity matrix has the entries 1 on the diagonal and 0 elsewhere, and `I x = x`. -/
theorem one_apply_and_mulVec (i j : Fin n) (x : Fin n → K) :
    (1 : Matrix (Fin n) (Fin n) K) i j = (if i = j then 1 else 0) ∧
      (1 : Matrix (Fin n) (Fin n) K) *ᵥ x = x :=
  ⟨Matrix.one_apply, one_mulVec x⟩

/-- The rules of the product: `(A B) C = A (B C)`, `A (B + B') = A B + A B'`,
`(A + A') B = A B + A' B`, `c (A B) = (c A) B = A (c B)`, and `I A = A = A I`. -/
@[book "prop:product-rules"]
theorem product_rules (A A' : Matrix (Fin m) (Fin n) K) (B B' : Matrix (Fin n) (Fin p) K)
    (C : Matrix (Fin p) (Fin q) K) (c : K) :
    A * B * C = A * (B * C) ∧ A * (B + B') = A * B + A * B' ∧
      (A + A') * B = A * B + A' * B ∧ c • (A * B) = (c • A) * B ∧ c • (A * B) = A * (c • B) ∧
      (1 : Matrix (Fin m) (Fin m) K) * A = A ∧ A * (1 : Matrix (Fin n) (Fin n) K) = A :=
  ⟨Matrix.mul_assoc A B C, Matrix.mul_add A B B', Matrix.add_mul A A' B,
    (Matrix.smul_mul c A B).symm, (Matrix.mul_smul A c B).symm, Matrix.one_mul A,
    Matrix.mul_one A⟩

/-! ### Inverses -/

/-- `B` is an inverse of the square matrix `A` when `A B = I` and `B A = I`. -/
@[book "def:inverse-matrix"]
def IsInverse (A B : Matrix (Fin n) (Fin n) K) : Prop :=
  A * B = 1 ∧ B * A = 1

/-- A matrix has an inverse exactly when it is a unit, and then the inverse is `A⁻¹`. -/
theorem IsInverse.eq_inv {A B : Matrix (Fin n) (Fin n) K} (h : IsInverse A B) : B = A⁻¹ :=
  (inv_eq_right_inv h.1).symm

theorem exists_isInverse_iff {A : Matrix (Fin n) (Fin n) K} :
    (∃ B, IsInverse A B) ↔ IsUnit A := by
  constructor
  · rintro ⟨B, h1, h2⟩
    exact ⟨⟨A, B, h1, h2⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨↑u⁻¹, u.mul_inv, u.inv_mul⟩

/-- If `A B = I` for square matrices `A` and `B`, then `B A = I`, so `B` is the inverse of `A`. -/
@[book "thm:one-sided-inverse"]
theorem isInverse_of_mul_eq_one {A B : Matrix (Fin n) (Fin n) K} (h : A * B = 1) :
    IsInverse A B ∧ B = A⁻¹ :=
  ⟨⟨h, mul_eq_one_comm.mp h⟩, (inv_eq_right_inv h).symm⟩

/-- If `A` and `B` are invertible, then `A B` is invertible and `(A B)⁻¹ = B⁻¹ A⁻¹`. -/
@[book "prop:inverse-product"]
theorem inverse_product {A B : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (A * B) ∧ (A * B)⁻¹ = B⁻¹ * A⁻¹ :=
  ⟨hA.mul hB, Matrix.mul_inv_rev A B⟩

/-! ### Elementary matrices -/

/-- An elementary matrix is a matrix that one row operation makes from the identity. -/
@[book "def:elementary-matrix"]
def IsElementary (E : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ e : RowOp n K, E = e.apply 1

theorem RowOp.apply_one (e : RowOp n K) : e.apply 1 = e.toMatrix :=
  Matrix.mul_one _

theorem RowOp.isUnit_toMatrix (e : RowOp n K) : IsUnit e.toMatrix := by
  rw [RowOp.toMatrix_eq_toGL]
  exact Units.isUnit _

/-- A row operation is multiplication on the left by its elementary matrix `E = e(I)`: the swap
`R_i ↔ R_j`, the scaling `R_i → c R_i` and the step `R_i → R_i + c R_j` of `A` are `E A`. -/
@[book "prop:row-operation-product"]
theorem rowOp_apply_eq_mul (e : RowOp n K) (A : Matrix (Fin n) (Fin p) K) :
    e.apply A = e.apply 1 * A ∧
      (∀ i j : Fin n, (RowOp.swap i j : RowOp n K).apply A = A.submatrix (Equiv.swap i j) id) ∧
      (∀ (i : Fin n) (c : K) (hc : c ≠ 0),
        (RowOp.scale i c hc).apply A = A.updateRow i (c • A i)) ∧
      (∀ (i j : Fin n) (c : K) (hij : i ≠ j),
        (RowOp.addMul i j c hij).apply A = A.updateRow i (A i + c • A j)) := by
  refine ⟨by rw [RowOp.apply_one]; rfl, fun i j => ?_, fun i c hc => ?_, fun i j c hij => ?_⟩
  · ext a b
    simp only [RowOp.apply, RowOp.toMatrix, submatrix_apply, id]
    rcases eq_or_ne a i with rfl | hai
    · rw [swap_mul_apply_left, Equiv.swap_apply_left]
    rcases eq_or_ne a j with rfl | haj
    · rw [swap_mul_apply_right, Equiv.swap_apply_right]
    · rw [swap_mul_of_ne hai haj, Equiv.swap_apply_of_ne_of_ne hai haj]
  · simp only [RowOp.apply, RowOp.toMatrix, rowScale_mul]
    rfl
  · ext a b
    simp only [RowOp.apply, RowOp.toMatrix]
    rcases eq_or_ne a i with rfl | hai
    · rw [transvection_mul_apply_same, updateRow_self]
      simp
    · rw [transvection_mul_apply_of_ne (ha := hai), updateRow_ne hai]

/-- A product of elementary matrices is invertible. -/
theorem isUnit_prod_toMatrix (l : List (RowOp n K)) : IsUnit (l.map RowOp.toMatrix).prod := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.prod_cons]
    exact e.isUnit_toMatrix.mul ih

/-- A diagonal matrix with entries that are not zero is a product of scalings. -/
theorem diagonal_eq_prod_scale (D : Fin n → K) (hD : ∀ i, D i ≠ 0) :
    diagonal D = ((List.ofFn fun i => RowOp.scale i (D i) (hD i)).map RowOp.toMatrix).prod := by
  have h : (RowOp.toMatrix ∘ fun i => RowOp.scale i (D i) (hD i)) =
      (⇑(diagonalRingHom (Fin n) K) ∘ fun i => Pi.mulSingle i (D i)) := rfl
  rw [List.map_ofFn, h, ← List.map_ofFn, ← map_list_prod, List.prod_ofFn,
    Finset.univ_prod_mulSingle]
  rfl

/-- The identity matrix is in reduced echelon form. -/
theorem isReducedRowEchelon_one : (1 : Matrix (Fin n) (Fin n) K).IsReducedRowEchelon := by
  have lead : ∀ i c : Fin n, (1 : Matrix (Fin n) (Fin n) K).IsLeadingEntry i c ↔ c = i := by
    intro i c
    constructor
    · rintro ⟨h0, h1⟩
      by_contra hci
      exact h1 (one_apply_ne' hci)
    · rintro rfl
      exact ⟨fun j hj => one_apply_ne' hj.ne, by simp⟩
  refine ⟨fun i₁ i₂ hlt j₂ h => ?_, fun i c h => ?_, fun i₁ i₂ c hlt h => ?_⟩
  · rcases lt_or_ge i₁ j₂ with hj | hj
    · have := h i₁ hj
      simp at this
    · exact one_apply_ne' (lt_of_le_of_lt hj hlt).ne
  · rw [(lead i c).mp h, one_apply_eq]
  · rw [(lead i₂ c).mp h]
    exact one_apply_ne hlt.ne

variable [DecidableEq K] in
/-- For a square matrix `A` these are equivalent: `A` is invertible; `A x = 0` has only the
solution `x = 0`; the reduced echelon form of `A` is `I`; `A` is a product of elementary
matrices. -/
@[book "thm:invertible-elementary"]
theorem invertible_tfae (A : Matrix (Fin n) (Fin n) K) :
    [IsUnit A, ∀ x, A *ᵥ x = 0 → x = 0, rref A = 1,
      ∃ l : List (RowOp n K), A = (l.map RowOp.toMatrix).prod].TFAE := by
  tfae_have 1 ↔ 2 := by
    rw [← mulVec_injective_iff_isUnit]
    exact injective_iff_map_eq_zero A.mulVecLin
  tfae_have 1 → 3 := by
    rintro ⟨u, rfl⟩
    have h1 : (u : Matrix (Fin n) (Fin n) K).RowEquivalent 1 :=
      ⟨u⁻¹, by
        change u⁻¹ • (u : Matrix (Fin n) (Fin n) K) = 1
        rw [Units.smul_def, smul_eq_mul, u.inv_mul]⟩
    exact (existsUnique_rowEquivalent_isReducedRowEchelon (u : Matrix (Fin n) (Fin n) K)).unique
      ⟨rref_isReducedRowEchelon _, rowEquivalent_rref _⟩ ⟨isReducedRowEchelon_one, h1⟩
  tfae_have 3 → 1 := by
    intro h
    obtain ⟨g, hg⟩ := rowEquivalent_rref A
    have hg' : g • A = 1 := hg.trans h
    rw [Units.smul_def, smul_eq_mul] at hg'
    exact (isUnit_iff_isUnit_det A).mpr (isUnit_det_of_left_inverse hg')
  tfae_have 4 → 1 := by
    rintro ⟨l, rfl⟩
    exact isUnit_prod_toMatrix l
  tfae_have 1 → 4 := by
    intro hA
    obtain ⟨L, L', D, hLD⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
    have hD : ∀ i, D i ≠ 0 := by
      intro i hi
      have hdet := (isUnit_iff_isUnit_det A).mp hA
      rw [hLD, det_mul, det_mul, det_diagonal, Finset.prod_eq_zero (mem_univ i) hi, mul_zero,
        zero_mul] at hdet
      exact not_isUnit_zero hdet
    let f : TransvectionStruct (Fin n) K → RowOp n K := fun t => RowOp.addMul t.i t.j t.c t.hij
    have hf : ∀ L : List (TransvectionStruct (Fin n) K),
        L.map TransvectionStruct.toMatrix = (L.map f).map RowOp.toMatrix := by
      intro L
      rw [List.map_map]
      rfl
    refine ⟨L.map f ++ List.ofFn (fun i => RowOp.scale i (D i) (hD i)) ++ L'.map f, ?_⟩
    rw [hLD, List.map_append, List.map_append, List.prod_append, List.prod_append, hf L, hf L',
      ← diagonal_eq_prod_scale D hD]
  tfae_finish

/-! ### The transpose -/

omit [Field K] in
/-- The transpose of the book: the `n × m` matrix with the entry `a_ji` in place `(i, j)`. -/
@[book "def:transpose"]
def transposeMat (A : Matrix (Fin m) (Fin n) K) : Matrix (Fin n) (Fin m) K :=
  Matrix.of fun i j => A j i

omit [Field K] in
/-- The transpose of the book is the transpose `Aᵀ` of Mathlib. -/
theorem transposeMat_eq (A : Matrix (Fin m) (Fin n) K) : transposeMat A = Aᵀ :=
  rfl

omit [Field K] in
/-- The transpose `Aᵀ` has the entry `a_ji` in place `(i, j)`. -/
theorem transpose_apply' (A : Matrix (Fin m) (Fin n) K) (i : Fin n) (j : Fin m) :
    Aᵀ i j = A j i :=
  rfl

/-- `(Aᵀ)ᵀ = A`, `(A + B)ᵀ = Aᵀ + Bᵀ`, `(c A)ᵀ = c Aᵀ` and `Iᵀ = I`. -/
@[book "prop:transpose-rules"]
theorem transpose_rules (A B : Matrix (Fin m) (Fin n) K) (c : K) :
    Aᵀᵀ = A ∧ (A + B)ᵀ = Aᵀ + Bᵀ ∧ (c • A)ᵀ = c • Aᵀ ∧ (1 : Matrix (Fin n) (Fin n) K)ᵀ = 1 :=
  ⟨transpose_transpose A, transpose_add A B, transpose_smul c A, transpose_one⟩

/-- `(A B)ᵀ = Bᵀ Aᵀ`. If `A` is invertible, so is `Aᵀ`, and `(Aᵀ)⁻¹ = (A⁻¹)ᵀ`. -/
@[book "prop:transpose-product"]
theorem transpose_product (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K)
    (C : Matrix (Fin n) (Fin n) K) (hC : IsUnit C) :
    (A * B)ᵀ = Bᵀ * Aᵀ ∧ IsUnit Cᵀ ∧ Cᵀ⁻¹ = C⁻¹ᵀ := by
  refine ⟨transpose_mul A B, ?_, (transpose_nonsing_inv C).symm⟩
  rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  exact hC

/-- `(A x) · y = x · (Aᵀ y)`. -/
theorem mulVec_dotProduct_eq (A : Matrix (Fin m) (Fin n) K) (x : Fin n → K) (y : Fin m → K) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- A square matrix is symmetric when `Aᵀ = A`. -/
@[book "def:symmetric-matrix"]
def IsSymmetric (A : Matrix (Fin n) (Fin n) K) : Prop :=
  Aᵀ = A

omit [Field K] in
/-- A symmetric matrix of the book is a symmetric matrix `Matrix.IsSymm` of Mathlib. -/
theorem isSymmetric_iff_isSymm (A : Matrix (Fin n) (Fin n) K) : IsSymmetric A ↔ A.IsSymm :=
  Iff.rfl

/-- A square matrix is symmetric when `a_ij = a_ji` for all `i` and `j`. The matrix `Aᵀ A` is
symmetric for each `A`. -/
theorem isSymm_iff' (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin m) (Fin n) K) :
    (A.IsSymm ↔ ∀ i j, A i j = A j i) ∧ (Bᵀ * B).IsSymm :=
  ⟨⟨fun h i j => (IsSymm.ext_iff.mp h j i), fun h => IsSymm.ext_iff.mpr fun i j => h j i⟩,
    isSymm_transpose_mul_self B⟩

/-! ### Blocks -/

/-- The block in the row group `I` and the column group `J` of a matrix whose rows are cut into
groups of sizes `a I` and whose columns are cut into groups of sizes `b J`. -/
def block {r s : ℕ} {a : Fin r → ℕ} {b : Fin s → ℕ}
    (A : Matrix (Σ I, Fin (a I)) (Σ J, Fin (b J)) K) (I : Fin r) (J : Fin s) :
    Matrix (Fin (a I)) (Fin (b J)) K :=
  Matrix.of fun i j => A ⟨I, i⟩ ⟨J, j⟩

/-- When the cuts of the columns of `A` match the cuts of the rows of `B`, the blocks of `A B` are
`(A B)_IJ = ∑ K, A_IK B_KJ`. For two by two blocks this is the formula of `fromBlocks`. -/
@[book "prop:block-product"]
theorem block_mul {r s t : ℕ} {a : Fin r → ℕ} {b : Fin s → ℕ} {c : Fin t → ℕ}
    (A : Matrix (Σ I, Fin (a I)) (Σ L, Fin (b L)) K)
    (B : Matrix (Σ L, Fin (b L)) (Σ J, Fin (c J)) K) (I : Fin r) (J : Fin t) :
    block (A * B) I J = ∑ L, block A I L * block B L J := by
  ext i j
  simp only [block, of_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_sigma]

theorem block_mul_two {m₁ m₂ n₁ n₂ p₁ p₂ : ℕ}
    (A₁₁ : Matrix (Fin m₁) (Fin n₁) K) (A₁₂ : Matrix (Fin m₁) (Fin n₂) K)
    (A₂₁ : Matrix (Fin m₂) (Fin n₁) K) (A₂₂ : Matrix (Fin m₂) (Fin n₂) K)
    (B₁₁ : Matrix (Fin n₁) (Fin p₁) K) (B₁₂ : Matrix (Fin n₁) (Fin p₂) K)
    (B₂₁ : Matrix (Fin n₂) (Fin p₁) K) (B₂₂ : Matrix (Fin n₂) (Fin p₂) K) :
    fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      fromBlocks (A₁₁ * B₁₁ + A₁₂ * B₂₁) (A₁₁ * B₁₂ + A₁₂ * B₂₂)
        (A₂₁ * B₁₁ + A₂₂ * B₂₁) (A₂₁ * B₁₂ + A₂₂ * B₂₂) :=
  fromBlocks_multiply _ _ _ _ _ _ _ _

/-! ### LU factorization -/

/-- `A = L U` is an LU factorization: `L` is unit lower triangular (zero above the diagonal and
1 on it), and `U` is upper triangular (zero below the diagonal). -/
@[book "def:lu-factorization"]
def IsLU (A L U : Matrix (Fin n) (Fin n) K) : Prop :=
  L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular ∧ A = L * U

/-- One step of elimination: subtract `a_i1 / a_11` times row 1 from each row `i` below it, and
keep the rows and columns `2, ..., n` of the result. -/
def elimStep (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ

/-- Elimination on `A` needs no row exchange: each pivot that it divides by is not zero. The last
pivot is not divided by, so it may be zero. -/
def NoExchange : (n : ℕ) → Matrix (Fin n) (Fin n) K → Prop
  | 0, _ => True
  | 1, _ => True
  | n + 2, A => A 0 0 ≠ 0 ∧ NoExchange (n + 1) (elimStep A)

/-- The factor `L` of one step: the multipliers `a_i1 / a_11` in column 1 and `L'` below. -/
def luL (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (L' : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → K) (Fin.cons 1 0)
    fun i => Fin.cons (A i.succ 0 / A 0 0) (L' i))

/-- The factor `U` of one step: row 1 of `A`, and `U'` below and to the right. -/
def luU (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (U' : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → K) (A 0) fun i => Fin.cons 0 (U' i))

theorem isLU_step {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (h0 : A 0 0 ≠ 0)
    {L' U' : Matrix (Fin n) (Fin n) K} (h : IsLU (elimStep A) L' U') :
    IsLU A (luL A L') (luU A U') := by
  obtain ⟨hL, hL1, hU, hA⟩ := h
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, ?_⟩
  · change i < j at hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j => simp [luL]
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j => simpa [luL] using hL (Fin.succ_lt_succ_iff.mp hij)
  · induction i using Fin.cases with
    | zero => simp [luL]
    | succ i => simpa [luL] using hL1 i
  · change j < i at hij
    induction i using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero _)
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [luU]
      | succ j => simpa [luU] using hU (Fin.succ_lt_succ_iff.mp hij)
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    induction i using Fin.cases with
    | zero => simp [luL, luU]
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [luL, luU, div_mul_cancel₀ _ h0]
      | succ j =>
        have hij := congrFun (congrFun hA i) j
        simp only [elimStep, of_apply, Matrix.mul_apply] at hij
        simp only [luL, luU, of_apply, Fin.cons_zero, Fin.cons_succ]
        rw [← hij]
        ring

/-- If elimination on `A` needs no row exchange, then `A = L U`, where `U` is the matrix at the
end of elimination and `L` is unit lower triangular with the multipliers below the diagonal.
If `A` is invertible, the factorization is unique (`isLU_unique`).

Partial: The theorem gives a unit lower triangular `L` and an upper triangular `U` with
`A = L U`. It does not state that `U` is the matrix at the end of elimination or that the entries
of `L` below the diagonal are the multipliers. -/
@[book "thm:lu"]
theorem exists_isLU : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), NoExchange n A →
    ∃ L U, IsLU A L U
  | 0, A, _ => ⟨1, 1, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by ext i; exact i.elim0⟩
  | 1, A, _ => by
    refine ⟨1, A, fun i j h => ?_, fun i => one_apply_eq i, fun i j h => ?_,
      (Matrix.one_mul A).symm⟩
    · exact absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
    · exact absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  | n + 2, A, ⟨h0, h⟩ => by
    obtain ⟨L', U', hLU⟩ := exists_isLU (n + 1) (elimStep A) h
    exact ⟨_, _, isLU_step h0 hLU⟩

/-- A unit lower triangular matrix has determinant 1. -/
theorem det_unitLower {L : Matrix (Fin n) (Fin n) K} (hL : L.IsLowerTriangular)
    (h1 : ∀ i, L i i = 1) : L.det = 1 := by
  rw [det_of_isLowerTriangular L hL]
  simp [h1]

/-- If `A` is invertible, its LU factorization is unique. -/
@[book "thm:lu"]
theorem isLU_unique {A L₁ U₁ L₂ U₂ : Matrix (Fin n) (Fin n) K} (hA : IsUnit A)
    (h₁ : IsLU A L₁ U₁) (h₂ : IsLU A L₂ U₂) : L₁ = L₂ ∧ U₁ = U₂ := by
  obtain ⟨hL₁, hL₁1, hU₁, hA₁⟩ := h₁
  obtain ⟨hL₂, hL₂1, hU₂, hA₂⟩ := h₂
  have dL₁ : IsUnit L₁.det := by rw [det_unitLower hL₁ hL₁1]; exact isUnit_one
  have dL₂ : IsUnit L₂.det := by rw [det_unitLower hL₂ hL₂1]; exact isUnit_one
  have dA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  have dU₁ : IsUnit U₁.det := by
    rw [hA₁, det_mul, det_unitLower hL₁ hL₁1, one_mul] at dA
    exact dA
  let := invertibleOfIsUnitDet L₂ dL₂
  let := invertibleOfIsUnitDet U₁ dU₁
  -- X = L₂⁻¹ L₁ = U₂ U₁⁻¹ is lower and upper triangular
  set X := L₂⁻¹ * L₁ with hX
  have hXU : X = U₂ * U₁⁻¹ := by
    calc X = L₂⁻¹ * (L₁ * U₁) * U₁⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv U₁ dU₁, Matrix.mul_one]
      _ = L₂⁻¹ * (L₂ * U₂) * U₁⁻¹ := by rw [← hA₁, hA₂]
      _ = U₂ * U₁⁻¹ := by rw [← Matrix.mul_assoc, nonsing_inv_mul L₂ dL₂, Matrix.one_mul]
  have lowX : X.IsLowerTriangular :=
    (blockTriangular_inv_of_blockTriangular hL₂).mul hL₁
  have upX : X.IsUpperTriangular := by
    rw [hXU]
    exact hU₂.mul (blockTriangular_inv_of_blockTriangular hU₁)
  have offX : ∀ i j, i ≠ j → X i j = 0 := by
    intro i j hij
    rcases hij.lt_or_gt with h | h
    · exact lowX (by simpa using h)
    · exact upX h
  have hL : L₁ = L₂ * X := by
    rw [hX, ← Matrix.mul_assoc, mul_nonsing_inv L₂ dL₂, Matrix.one_mul]
  have diagX : ∀ i, X i i = 1 := by
    intro i
    have := congrFun (congrFun hL i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => by rw [offX k i hk, mul_zero])
      (fun h => absurd (mem_univ i) h), hL₁1, hL₂1, one_mul] at this
    exact this.symm
  have X1 : X = 1 := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [diagX, one_apply_eq]
    · rw [offX i j hij, one_apply_ne hij]
  have hL12 : L₁ = L₂ := by rw [hL, X1, Matrix.mul_one]
  refine ⟨hL12, ?_⟩
  calc U₁ = L₂⁻¹ * (L₁ * U₁) := by rw [hL12, ← Matrix.mul_assoc, nonsing_inv_mul L₂ dL₂,
        Matrix.one_mul]
    _ = L₂⁻¹ * (L₂ * U₂) := by rw [← hA₁, hA₂]
    _ = U₂ := by rw [← Matrix.mul_assoc, nonsing_inv_mul L₂ dL₂, Matrix.one_mul]

/-- A permutation matrix is a matrix whose rows are the rows of `I_n` in some order: row `i` of
`P` is row `σ i` of `I` for a permutation `σ`. -/
@[book "def:permutation-matrix"]
def IsPermutationMatrix (P : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i, P i = (1 : Matrix (Fin n) (Fin n) K) (σ i)

/-- The permutation matrices of the book are the matrices `σ.permMatrix K` of Mathlib. -/
theorem isPermutationMatrix_iff (P : Matrix (Fin n) (Fin n) K) :
    IsPermutationMatrix P ↔ ∃ σ : Equiv.Perm (Fin n), P = σ.permMatrix K := by
  have key : ∀ σ : Equiv.Perm (Fin n), ∀ i j,
      σ.permMatrix K i j = (1 : Matrix (Fin n) (Fin n) K) (σ i) j := by
    intro σ i j
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.one_apply]
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨σ, by ext i j; rw [h i, key]⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨σ, fun i => funext fun j => key σ i j⟩

/-- A permutation matrix `P` has the rows of `I` in the order of a permutation `σ`. Row `i` of
`P A` is row `σ i` of `A`, and `Pᵀ P = I`. -/
theorem permMatrix_mul_eq (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin p) K) :
    σ.permMatrix K * A = A.submatrix σ id ∧ (σ.permMatrix K)ᵀ * σ.permMatrix K = 1 := by
  refine ⟨PEquiv.toMatrix_toPEquiv_mul σ A, ?_⟩
  rw [transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-! ### Walks in a graph -/

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
/-- The adjacency matrix of a graph has the entry 1 in place `(i, j)` if the vertices `i` and `j`
are joined by an edge, and 0 if not. -/
@[book "def:adjacency-matrix"]
def adjMat : Matrix V V ℕ :=
  Matrix.of fun i j => if G.Adj i j then 1 else 0

omit [Fintype V] [DecidableEq V] in
/-- The adjacency matrix of the book is `G.adjMatrix ℕ` of Mathlib. -/
theorem adjMat_eq : adjMat G = G.adjMatrix ℕ := by
  ext i j
  simp [adjMat, SimpleGraph.adjMatrix_apply]

omit [Fintype V] [DecidableEq V] in
/-- The adjacency matrix of a graph has the entry 1 in place `(i, j)` if the vertices `i` and `j`
are joined by an edge, and 0 if not. -/
theorem adjMatrix_apply' (i j : V) :
    G.adjMatrix ℕ i j = if G.Adj i j then 1 else 0 :=
  SimpleGraph.adjMatrix_apply G i j

/-- The entry `(i, j)` of `A ^ k` is the number of walks of length `k` from `i` to `j`. -/
@[book "thm:walks"]
theorem adjMatrix_pow_apply (k : ℕ) (i j : V) :
    (G.adjMatrix ℕ ^ k) i j = Fintype.card {w : G.Walk i j | w.length = k} :=
  G.adjMatrix_pow_apply_eq_card_walk k i j

end Math3.A1
