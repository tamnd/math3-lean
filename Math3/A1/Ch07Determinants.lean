/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Math3.A1.Ch03Matrices

/-!
# A1 Chapter 7: Determinants

This module states and proves the results of Chapter 7 of the volume A1. A square matrix over a
field `K` is `A : Matrix (Fin n) (Fin n) K`, and its determinant is Mathlib's `Matrix.det`.

* The axioms: `IsDetLike f` says that `f` is linear in each row, is zero when two rows are equal,
  and takes the value 1 at `I`. `isDetLike_iff` shows that `Matrix.det` is the only such function.
* Elimination: `RowOp.detFactor` is the factor by which one row operation multiplies the
  determinant, and `det_eq_of_rowOps` computes `det A` from the pivots of an echelon form.
* The sign of a permutation is `(-1)` to the number of its `inversions`, and the determinant is
  the sum over all permutations of the signed products.
* Cofactors: `minor` and `cofactor`, the expansion along any row or column, and the recursive
  algorithm `cofactorDet`, which gives `Matrix.det`.
* The product rule, the adjugate, Cramer's rule, and the volume: the map `x ↦ A x` multiplies the
  volume of each set by `|det A|`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Matrix Finset Equiv

namespace Math3.A1

variable {K : Type*} [Field K] {n : ℕ}

/-! ### Area and volume -/

/-- The parallelepiped built on the vectors `v_1, ..., v_n` is the set of the points
`t_1 v_1 + ... + t_n v_n` with each `t_i` between 0 and 1. -/
@[book "def:parallelepiped"]
def parallelepipedOf (v : Fin n → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ t : Fin n → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ x = ∑ i, t i • v i}

/-- The parallelepiped of the book is Mathlib's `parallelepiped`. -/
theorem parallelepipedOf_eq (v : Fin n → Fin n → ℝ) : parallelepipedOf v = parallelepiped v := by
  ext x
  rw [mem_parallelepiped_iff]
  simp only [parallelepipedOf, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
    Pi.one_apply]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ⟨fun i => (ht i).1, fun i => (ht i).2⟩, rfl⟩
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨t, fun i => ⟨h0 i, h1 i⟩, rfl⟩

/-! ### The axioms -/

/-- A determinant function on `n × n` matrices is a function `D` with three properties.
(1) `D` is linear in each row when the other rows are fixed.
(2) If two rows of `A` are equal, then `D(A) = 0`.
(3) `D(I) = 1`. -/
@[book "def:determinant"]
structure IsDetLike (D : Matrix (Fin n) (Fin n) K → K) : Prop where
  /-- Linear in row `i`: the sum. -/
  add_row : ∀ (A : Matrix (Fin n) (Fin n) K) (i : Fin n) (u v : Fin n → K),
    D (A.updateRow i (u + v)) = D (A.updateRow i u) + D (A.updateRow i v)
  /-- Linear in row `i`: the multiple. -/
  smul_row : ∀ (A : Matrix (Fin n) (Fin n) K) (i : Fin n) (c : K) (u : Fin n → K),
    D (A.updateRow i (c • u)) = c * D (A.updateRow i u)
  /-- Two equal rows give zero. -/
  eq_rows : ∀ (A : Matrix (Fin n) (Fin n) K) (i j : Fin n), i ≠ j → A i = A j → D A = 0
  /-- The value at the identity. -/
  one : D 1 = 1

/-- `Matrix.det` has the three properties. -/
theorem isDetLike_det : IsDetLike (Matrix.det : Matrix (Fin n) (Fin n) K → K) where
  add_row A i u v := det_updateRow_add A i u v
  smul_row A i c u := det_updateRow_smul A i c u
  eq_rows _ _ _ hij h := det_zero_of_row_eq hij h
  one := det_one

namespace IsDetLike

variable {D : Matrix (Fin n) (Fin n) K → K}

/-- A determinant function as an alternating map of the `n` rows. -/
def toAlternatingMap (hD : IsDetLike D) : (Fin n → K) [⋀^Fin n]→ₗ[K] K where
  toFun v := D (Matrix.of v)
  map_update_add' v i x y := by
    rename_i inst
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    exact hD.add_row (Matrix.of v) i x y
  map_update_smul' v i c x := by
    rename_i inst
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    exact hD.smul_row (Matrix.of v) i c x
  map_eq_zero_of_eq' v i j h hij := hD.eq_rows (Matrix.of v) i j hij h

end IsDetLike

/-- There is exactly one determinant function: a function with the three properties is
`Matrix.det`. -/
@[book "thm:det-unique"]
theorem isDetLike_iff (D : Matrix (Fin n) (Fin n) K → K) : IsDetLike D ↔ D = Matrix.det := by
  refine ⟨fun hD => ?_, fun h => h ▸ isDetLike_det⟩
  have key := hD.toAlternatingMap.eq_smul_basis_det (Pi.basisFun K (Fin n))
  have h1 : Matrix.of ⇑(Pi.basisFun K (Fin n)) = (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    rw [of_apply, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
    simp only [eq_comm]
  funext A
  have h : hD.toAlternatingMap (fun i => A i) =
      hD.toAlternatingMap ⇑(Pi.basisFun K (Fin n)) * A.det := by
    conv_lhs => rw [key]
    rw [smul_apply, Pi.basisFun_det_apply, smul_eq_mul]
    rfl
  change D A = D (Matrix.of ⇑(Pi.basisFun K (Fin n))) * A.det at h
  rw [h, h1, hD.one, one_mul]

/-- Three consequences of the axioms: a zero row gives determinant `0`, exchanging two rows
changes the sign, and adding a multiple of one row to another row changes nothing. -/
@[book "prop:axiom-consequences"]
theorem det_axiom_consequences (A : Matrix (Fin n) (Fin n) K) {i j : Fin n} (hij : i ≠ j)
    (c : K) :
    (A i = 0 → A.det = 0) ∧ (A.submatrix (Equiv.swap i j) id).det = -A.det ∧
      (A.updateRow i (A i + c • A j)).det = A.det := by
  refine ⟨fun h => det_eq_zero_of_row_eq_zero i (fun k => by simp [h]), ?_,
    det_updateRow_add_smul_self A hij c⟩
  rw [det_permute, Perm.sign_swap hij]
  simp

/-! ### Computing by elimination -/

/-- The determinant of a triangular matrix is the product of its diagonal entries. -/
@[book "prop:triangular-det"]
theorem det_triangular (A : Matrix (Fin n) (Fin n) K) :
    (A.IsUpperTriangular → A.det = ∏ i, A i i) ∧ (A.IsLowerTriangular → A.det = ∏ i, A i i) :=
  ⟨det_of_isUpperTriangular, det_of_isLowerTriangular A⟩

/-- The factor by which a row operation multiplies the determinant: `-1` for an exchange of two
different rows, `c` for the scaling of a row by `c`, and `1` for adding a multiple of a row. -/
def RowOp.detFactor : RowOp n K → K
  | .swap i j => if i = j then 1 else -1
  | .scale _ c _ => c
  | .addMul _ _ _ _ => 1

theorem RowOp.det_toMatrix (e : RowOp n K) : e.toMatrix.det = e.detFactor := by
  cases e with
  | swap i j =>
    rw [toMatrix, detFactor, Matrix.swap, det_permutation, Perm.sign_swap']
    split_ifs <;> simp
  | scale i c _ =>
    rw [toMatrix, detFactor, rowScale, det_diagonal, Fintype.prod_pi_mulSingle']
  | addMul i j c hij =>
    rw [toMatrix, detFactor, det_transvection_of_ne _ _ hij]

theorem RowOp.detFactor_ne_zero (e : RowOp n K) : e.detFactor ≠ 0 := by
  cases e with
  | swap i j => rw [detFactor]; split_ifs <;> simp
  | scale _ c hc => exact hc
  | addMul _ _ _ _ => exact one_ne_zero

/-- One row operation multiplies the determinant by its factor. -/
theorem RowOp.det_apply (e : RowOp n K) (A : Matrix (Fin n) (Fin n) K) :
    (e.apply A).det = e.detFactor * A.det := by
  rw [apply, det_mul, det_toMatrix]

/-- Row operations multiply the determinant by the product of their factors. -/
theorem det_listProd_mul (l : List (RowOp n K)) (A : Matrix (Fin n) (Fin n) K) :
    ((l.map RowOp.toMatrix).prod * A).det = (l.map RowOp.detFactor).prod * A.det := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, det_mul, ih, RowOp.det_toMatrix,
      List.map_cons, List.prod_cons, mul_assoc]

/-- If row operations bring `A` to an upper triangular `U`, then `det A` is the product of the
pivots `u_11 u_22 ... u_nn`, divided by the factors of the operations. With only exchanges and
additions of multiples of rows, this is `det A = (-1)^k u_11 ... u_nn` for `k` exchanges. -/
@[book "thm:det-elimination"]
theorem det_eq_of_rowOps (l : List (RowOp n K)) (A U : Matrix (Fin n) (Fin n) K)
    (hU : (l.map RowOp.toMatrix).prod * A = U) (hT : U.IsUpperTriangular) :
    A.det = ((l.map RowOp.detFactor).prod)⁻¹ * ∏ i, U i i := by
  have h0 : (l.map RowOp.detFactor).prod ≠ 0 :=
    List.prod_ne_zero (by simp [RowOp.detFactor_ne_zero])
  rw [← det_of_isUpperTriangular hT, ← hU, det_listProd_mul, inv_mul_cancel_left₀ h0]

/-- A square matrix is invertible if and only if its determinant is not zero. -/
@[book "thm:det-invertible"]
theorem isUnit_iff_det_ne_zero (A : Matrix (Fin n) (Fin n) K) : IsUnit A ↔ A.det ≠ 0 := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-! ### The formula with permutations -/

/-- The inversions of a permutation `σ` of `{1, ..., n}`: the pairs `i < j` with `σ(i) > σ(j)`. -/
def inversions (σ : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  {p | p.1 < p.2 ∧ σ p.2 < σ p.1}

theorem sign_eq_signAux (σ : Perm (Fin n)) : Perm.sign σ = Perm.signAux σ := by
  induction σ using Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    rw [Perm.sign_mul, Perm.signAux_mul, ih, Perm.sign_swap hxy, Perm.signAux_swap hxy]

theorem signAux_eq_neg_one_pow (σ : Perm (Fin n)) :
    Perm.signAux σ = (-1) ^ (inversions σ).card := by
  rw [Perm.signAux, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  refine Finset.card_nbij' (fun x => (x.2, x.1)) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Perm.mem_finPairsLT] at hx
    simp only [inversions, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨hx.1, lt_of_le_of_ne hx.2 (fun h => hx.1.ne' (σ.injective h))⟩
  · intro p hp
    simp only [inversions, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Perm.mem_finPairsLT]
    exact ⟨hp.1, hp.2.le⟩
  · intro x _
    rfl
  · intro p _
    rfl

/-- The sign of a permutation `σ` is `sgn(σ) = (-1)^N`, where `N` is the number of inversions of
`σ`. -/
@[book "def:permutation-sign"]
def permSign (σ : Perm (Fin n)) : ℤ :=
  (-1) ^ (inversions σ).card

/-- The sign of the book is Mathlib's `Equiv.Perm.sign`. -/
theorem permSign_eq_sign (σ : Perm (Fin n)) : permSign σ = (Perm.sign σ : ℤ) := by
  rw [permSign, sign_eq_signAux, signAux_eq_neg_one_pow]
  simp

/-- Exchanging two entries of the list `σ(1), ..., σ(n)` changes the sign. -/
@[book "lem:sign-exchange"]
theorem permSign_mul_swap (σ : Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    permSign (σ * Equiv.swap i j) = -permSign σ := by
  rw [permSign_eq_sign, permSign_eq_sign, Perm.sign_mul, Perm.sign_swap hij]
  push_cast
  ring

/-- The determinant is the sum over all permutations `σ` of `sgn(σ) a_{1σ(1)} ... a_{nσ(n)}`. -/
@[book "thm:det-formula"]
theorem det_eq_sum_perm (A : Matrix (Fin n) (Fin n) K) :
    A.det = ∑ σ : Perm (Fin n), (permSign σ : K) * ∏ i, A i (σ i) := by
  rw [← det_transpose, det_apply']
  simp [transpose_apply, permSign_eq_sign]

/-- The function that sends `A` to the sum over all permutations `σ` of
`sgn(σ) a_{1σ(1)} ... a_{nσ(n)}` satisfies the three rules of `def:determinant`. -/
@[book "thm:det-formula"]
theorem isDetLike_sum_perm :
    IsDetLike (fun A : Matrix (Fin n) (Fin n) K =>
      ∑ σ : Perm (Fin n), (permSign σ : K) * ∏ i, A i (σ i)) := by
  have h : (fun A : Matrix (Fin n) (Fin n) K =>
      ∑ σ : Perm (Fin n), (permSign σ : K) * ∏ i, A i (σ i)) = Matrix.det :=
    funext fun A => (det_eq_sum_perm A).symm
  rw [h]
  exact isDetLike_det

/-- A matrix and its transpose have the same determinant. -/
@[book "prop:det-transpose"]
theorem det_transpose' (A : Matrix (Fin n) (Fin n) K) : Aᵀ.det = A.det :=
  det_transpose A

/-! ### Cofactors -/

/-- The minor `M_ij` of `A` is the determinant of the matrix left when we delete row `i` and
column `j` of `A`. -/
@[book "def:minor"]
def minor (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i j : Fin (n + 1)) : K :=
  (A.submatrix i.succAbove j.succAbove).det

/-- The cofactor of `A` at `(i, j)` is `C_ij = (-1)^(i+j) M_ij`. -/
@[book "def:cofactor"]
def cofactor (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i j : Fin (n + 1)) : K :=
  (-1) ^ (i + j : ℕ) * minor A i j

/-- The expansion along row `i` and along column `j`:
`det A = a_i1 C_i1 + ... + a_in C_in = a_1j C_1j + ... + a_nj C_nj`. -/
@[book "prop:cofactor-expansion"]
theorem det_eq_sum_cofactor (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i j : Fin (n + 1)) :
    A.det = ∑ k, A i k * cofactor A i k ∧ A.det = ∑ k, A k j * cofactor A k j := by
  constructor
  · rw [det_succ_row A i]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cofactor, minor]
    ring
  · rw [det_succ_column A j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cofactor, minor]
    ring

/-- The determinant by cofactor expansion along the first row, applied again to each minor. -/
@[book "alg:det-cofactor"]
def cofactorDet : (n : ℕ) → Matrix (Fin n) (Fin n) K → K
  | 0, _ => 1
  | n + 1, A => ∑ j : Fin (n + 1),
      (-1) ^ (j : ℕ) * A 0 j * cofactorDet n (A.submatrix Fin.succ j.succAbove)

/-- The recursive algorithm gives the determinant. -/
@[book "alg:det-cofactor"]
theorem cofactorDet_eq_det : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), cofactorDet n A = A.det
  | 0, A => by simp [cofactorDet]
  | n + 1, A => by
    rw [cofactorDet, det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cofactorDet_eq_det n]

/-! ### The product rule -/

/-- `det(AB) = det(A) det(B)`, and for an invertible `A`, `det(A⁻¹) = 1 / det(A)`. -/
@[book "thm:det-product"]
theorem det_mul_and_inv (A B : Matrix (Fin n) (Fin n) K) :
    (A * B).det = A.det * B.det ∧ A⁻¹.det = (A.det)⁻¹ := by
  refine ⟨det_mul A B, ?_⟩
  rw [det_nonsing_inv, Ring.inverse_eq_inv']

/-! ### Cramer's rule and the inverse -/

/-- The adjugate of `A` is the transpose of the matrix of cofactors: its entry `(i, j)` is
`C_ji`. -/
@[book "def:adjugate"]
def adjugateOf (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => cofactor A j i

/-- The adjugate of the book is Mathlib's `Matrix.adjugate`. -/
theorem adjugateOf_eq (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : adjugateOf A = adjugate A := by
  ext i j
  rw [adjugateOf, of_apply, adjugate_fin_succ_eq_det_submatrix, cofactor, minor]

/-- `A adj(A) = adj(A) A = det(A) I`. So if `det A ≠ 0`, then `A⁻¹ = adj(A) / det(A)`. -/
@[book "prop:adjugate"]
theorem mul_adjugateOf (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    A * adjugateOf A = A.det • 1 ∧ adjugateOf A * A = A.det • 1 ∧
      (A.det ≠ 0 → A⁻¹ = (A.det)⁻¹ • adjugateOf A) := by
  rw [adjugateOf_eq]
  refine ⟨mul_adjugate A, adjugate_mul A, fun _ => ?_⟩
  rw [Matrix.inv_def]
  simp [Ring.inverse_eq_inv']

/-- Cramer's rule: if `det A ≠ 0`, then `A x = b` has exactly one solution, and
`x_i = det(B_i) / det(A)`, where `B_i` is `A` with column `i` replaced by `b`. -/
@[book "cor:cramer"]
theorem mulVec_eq_iff_cramer {A : Matrix (Fin n) (Fin n) K} (hA : A.det ≠ 0)
    (b x : Fin n → K) : A *ᵥ x = b ↔ ∀ i, x i = (A.updateCol i b).det / A.det := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hx : (fun i => (A.updateCol i b).det / A.det) = (A.det)⁻¹ • cramer A b := by
    ext i
    rw [Pi.smul_apply, cramer_apply, smul_eq_mul, div_eq_inv_mul]
  constructor
  · rintro rfl i
    have := det_smul_inv_mulVec_eq_cramer A (A *ᵥ x) hu
    rw [mulVec_mulVec, nonsing_inv_mul A hu, one_mulVec] at this
    have h := congrFun hx i
    rw [h, ← this, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hA]
  · intro h
    have : x = (A.det)⁻¹ • cramer A b := by
      rw [← hx]
      exact funext h
    rw [this, mulVec_smul, mulVec_cramer, smul_smul, inv_mul_cancel₀ hA, one_smul]

/-! ### Volume -/

/-- The map `x ↦ A x` of `ℝⁿ` multiplies the volume of each set by `|det A|`. In particular the
parallelepiped built on the columns of `A`, and so also the parallelepiped on its rows, has volume
`|det A|`. -/
@[book "thm:det-volume"]
theorem volume_image_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (s : Set (Fin n → ℝ)) :
    MeasureTheory.volume (Matrix.toLin' A '' s) =
      ENNReal.ofReal |A.det| * MeasureTheory.volume s := by
  rw [MeasureTheory.Measure.addHaar_image_linearMap, LinearMap.det_toLin']

/-- The parallelepiped built on the columns of `A` has volume `|det A|`. -/
@[book "thm:det-volume"]
theorem volume_parallelepipedOf_cols (A : Matrix (Fin n) (Fin n) ℝ) :
    MeasureTheory.volume (parallelepipedOf fun j => A.col j) = ENNReal.ofReal |A.det| := by
  have h : (parallelepipedOf fun j => A.col j) =
      Matrix.toLin' A '' parallelepiped (Pi.basisFun ℝ (Fin n)) := by
    rw [parallelepipedOf_eq, image_parallelepiped]
    congr 1
    funext j
    ext i
    simp [Pi.basisFun_apply, Matrix.toLin'_apply]
  have hbox : parallelepiped (Pi.basisFun ℝ (Fin n)) = Set.Icc 0 1 := by
    rw [parallelepiped_basis_eq]
    ext x
    simp [Set.mem_Icc, Pi.le_def, forall_and]
  rw [h, volume_image_mulVec, hbox, Real.volume_Icc_pi]
  simp

/-- The parallelepiped built on the rows of `A` has volume `|det A|`. -/
@[book "thm:det-volume"]
theorem volume_parallelepipedOf_rows (A : Matrix (Fin n) (Fin n) ℝ) :
    MeasureTheory.volume (parallelepipedOf fun i => A i) = ENNReal.ofReal |A.det| := by
  have h := volume_parallelepipedOf_cols Aᵀ
  rw [det_transpose] at h
  simpa [Matrix.col, Matrix.transpose_transpose] using h

/-! ### Exercises

The book marks these exercises with a Lean form. Their statements and proofs stay here, without a
tie, until the libraries `Exercises` and `Solutions` hold the exercises of A1. -/

/-- The Vandermonde determinant: `det [x_i^(j-1)] = ∏_{i<j} (x_j - x_i)`. -/
theorem det_vandermonde' (x : Fin n → K) :
    (vandermonde x).det = ∏ i : Fin n, ∏ j ∈ Ioi i, (x j - x i) :=
  det_vandermonde x

/-- A skew-symmetric matrix of odd size has determinant zero, when `2 ≠ 0` in `K`. -/
theorem det_eq_zero_of_skew_odd (A : Matrix (Fin n) (Fin n) K) (hA : Aᵀ = -A) (hn : Odd n)
    (h2 : (2 : K) ≠ 0) : A.det = 0 := by
  have h : A.det = -A.det := by
    conv_lhs => rw [← det_transpose, hA, det_neg, Fintype.card_fin, hn.neg_one_pow]
    ring
  have : (2 : K) * A.det = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left h2

/-- `det(cA) = c^n det(A)` for an `n × n` matrix `A`. -/
theorem det_smul' (A : Matrix (Fin n) (Fin n) K) (c : K) : (c • A).det = c ^ n * A.det := by
  rw [det_smul, Fintype.card_fin]

/-- A block triangular matrix: `det [[A, B], [0, D]] = det(A) det(D)`. -/
theorem det_blockTriangular' {p q : ℕ} (A : Matrix (Fin p) (Fin p) K)
    (B : Matrix (Fin p) (Fin q) K) (D : Matrix (Fin q) (Fin q) K) :
    (fromBlocks A B 0 D).det = A.det * D.det :=
  det_fromBlocks_zero₂₁ A B D

end Math3.A1
