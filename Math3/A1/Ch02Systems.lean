/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.Echelon.Pivot
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Set.Finite.Basic
import Math3.Core

/-!
# A1 Chapter 2: Systems of linear equations

This module states and proves the results of Chapter 2 of the volume A1. A system of `m`
equations in `n` unknowns over a field `K` is a matrix `A : Matrix (Fin m) (Fin n) K` and a
right side `b : Fin m → K`; its solutions are the vectors `x` with `A *ᵥ x = b`.

* `RowOp` is a row operation and `RowOp.apply` applies it. An operation gives a row-equivalent
  matrix, in the sense of Mathlib's `Matrix.RowEquivalent`.
* `rref` computes a reduced echelon form by Gauss-Jordan elimination. It is a function one can
  run with `#eval`. Its result satisfies Mathlib's `Matrix.IsReducedRowEchelon` and is
  row-equivalent to the input, and it is the only such matrix.
* `pivotRank` counts the pivots of `rref A`, and it agrees with Mathlib's `Matrix.rank`.
* The rest are the statements of the chapter on solution sets, and the operation counts of
  elimination.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Matrix Finset

namespace Math3.A1

variable {K : Type*} [Field K] {m n : ℕ}

/-! ### Linear systems -/

/-- A linear system of `m` equations in `n` unknowns: the matrix `A` of its coefficients `a_ij`
and the list `b` of its right sides `b_i`. Equation `i` reads `a_i1 x_1 + ... + a_in x_n = b_i`. -/
@[book "def:linear-system"]
abbrev LinearSystem (K : Type*) (m n : ℕ) := Matrix (Fin m) (Fin n) K × (Fin m → K)

/-- A solution of the system `(A, b)` is a vector `x` that satisfies each equation: `A x = b`. -/
def LinearSystem.IsSolution (S : LinearSystem K m n) (x : Fin n → K) : Prop :=
  S.1 *ᵥ x = S.2

/-- A linear system is homogeneous when all its right sides are zero: `b = 0`. -/
@[book "def:homogeneous-system"]
def LinearSystem.IsHomogeneous (S : LinearSystem K m n) : Prop :=
  S.2 = 0

/-- The vector `0` solves each homogeneous system. -/
theorem LinearSystem.IsHomogeneous.isSolution_zero {S : LinearSystem K m n} (h : S.IsHomogeneous) :
    S.IsSolution 0 := by
  rw [LinearSystem.IsSolution, h, mulVec_zero]

/-! ### Matrix times vector -/

/-- For a matrix A, vectors x, y and a number c: A(x + y) = Ax + Ay and A(cx) = c(Ax). -/
@[book "prop:mulvec-linear"]
theorem mulVec_add_smul (A : Matrix (Fin m) (Fin n) K) (x y : Fin n → K) (c : K) :
    A *ᵥ (x + y) = A *ᵥ x + A *ᵥ y ∧ A *ᵥ (c • x) = c • A *ᵥ x :=
  ⟨mulVec_add A x y, mulVec_smul A c x⟩

/-- If x and y solve Ax = 0, then so do x + y and cx for each number c. -/
@[book "prop:homogeneous-closed"]
theorem mulVec_add_smul_eq_zero {A : Matrix (Fin m) (Fin n) K} {x y : Fin n → K}
    (hx : A *ᵥ x = 0) (hy : A *ᵥ y = 0) (c : K) :
    A *ᵥ (x + y) = 0 ∧ A *ᵥ (c • x) = 0 := by
  rw [mulVec_add, mulVec_smul, hx, hy, add_zero, smul_zero]
  exact ⟨rfl, rfl⟩

/-! ### Row operations -/

/-- A row operation on a matrix is one of three moves: swap two rows; multiply a row by a number
that is not zero; add a multiple of one row to another row.

`addMul i j c` adds `c` times row `j` to row `i`. -/
@[book "def:row-operation"]
inductive RowOp (m : ℕ) (K : Type*) [Field K] where
  /-- Swap the rows `i` and `j`. -/
  | swap (i j : Fin m)
  /-- Multiply row `i` by `c`, which is not zero. -/
  | scale (i : Fin m) (c : K) (hc : c ≠ 0)
  /-- Add `c` times row `j` to row `i`, for `i ≠ j`. -/
  | addMul (i j : Fin m) (c : K) (hij : i ≠ j)

namespace RowOp

/-- The matrix of a row operation: applying the operation is multiplying by it on the left. -/
def toMatrix : RowOp m K → Matrix (Fin m) (Fin m) K
  | swap i j => Matrix.swap K i j
  | scale i c _ => Matrix.rowScale i c
  | addMul i j c _ => Matrix.transvection i j c

/-- The matrix of a row operation as an invertible matrix. -/
def toGL : RowOp m K → GL (Fin m) K
  | swap i j => GeneralLinearGroup.swap K i j
  | scale i c hc => GeneralLinearGroup.rowScale i (Units.mk0 c hc)
  | addMul i j c hij => GeneralLinearGroup.transvection i j hij c

theorem toMatrix_eq_toGL (e : RowOp m K) : e.toMatrix = (e.toGL : Matrix (Fin m) (Fin m) K) := by
  cases e <;> rfl

/-- Apply a row operation to a matrix. -/
def apply (e : RowOp m K) (A : Matrix (Fin m) (Fin n) K) : Matrix (Fin m) (Fin n) K :=
  e.toMatrix * A

/-- A row operation gives a row-equivalent matrix. -/
theorem rowEquivalent_apply (e : RowOp m K) (A : Matrix (Fin m) (Fin n) K) :
    A.RowEquivalent (e.apply A) :=
  ⟨e.toGL, by rw [apply, toMatrix_eq_toGL]; rfl⟩

end RowOp

/-- Two matrices of the same size are row-equivalent when row operations turn one into the other,
written `A ∼ B`. Each row operation is a product by an invertible matrix, and each invertible matrix
is a product of the matrices of row operations; so Mathlib states it as `B = E A` for some `E` in
`GL m K`, which is `Matrix.RowEquivalent`. -/
@[book "def:row-equivalent"]
def RowEquiv (A B : Matrix (Fin m) (Fin n) K) : Prop :=
  A.RowEquivalent B

/-- Row-equivalence of the book is `Matrix.RowEquivalent` of Mathlib. -/
theorem rowEquiv_iff (A B : Matrix (Fin m) (Fin n) K) : RowEquiv A B ↔ A.RowEquivalent B :=
  Iff.rfl

/-- One row operation gives a row-equivalent matrix. -/
theorem RowOp.rowEquiv_apply (e : RowOp m K) (A : Matrix (Fin m) (Fin n) K) :
    RowEquiv A (e.apply A) :=
  RowOp.rowEquivalent_apply e A

/-! ### Echelon forms -/

/-- A matrix is in echelon form when each zero row lies below each nonzero row, and the leading
entry of each nonzero row lies to the right of the leading entry of the row above it. This is
`Matrix.IsRowEchelon` of Mathlib. -/
@[book "def:echelon-form"]
def IsEchelon (A : Matrix (Fin m) (Fin n) K) : Prop :=
  A.IsRowEchelon

/-- The echelon form of the book is `Matrix.IsRowEchelon` of Mathlib. -/
theorem isEchelon_iff (A : Matrix (Fin m) (Fin n) K) : IsEchelon A ↔ A.IsRowEchelon :=
  Iff.rfl

/-- A pivot of a matrix in echelon form is the leading entry of a nonzero row: the entry `(i, j)`
is a pivot when it is not zero and the entries of row `i` to its left are zero. A column that holds
a pivot is a pivot column. -/
@[book "def:pivot"]
def IsPivot (A : Matrix (Fin m) (Fin n) K) (i : Fin m) (j : Fin n) : Prop :=
  A.IsLeadingEntry i j

/-- A pivot of the book is a leading entry `Matrix.IsLeadingEntry` of Mathlib. -/
theorem isPivot_iff (A : Matrix (Fin m) (Fin n) K) (i : Fin m) (j : Fin n) :
    IsPivot A i j ↔ A.IsLeadingEntry i j :=
  Iff.rfl

/-- The column `j` of `A` is a pivot column when it holds a pivot. -/
def IsPivotColumn (A : Matrix (Fin m) (Fin n) K) (j : Fin n) : Prop :=
  ∃ i, IsPivot A i j

/-- A matrix is in reduced echelon form when it is in echelon form, each pivot is 1, and each
pivot is the only nonzero entry of its column. This is `Matrix.IsReducedRowEchelon` of
Mathlib. -/
@[book "def:reduced-echelon-form"]
def IsReducedEchelon (A : Matrix (Fin m) (Fin n) K) : Prop :=
  A.IsReducedRowEchelon

/-- The reduced echelon form of the book is `Matrix.IsReducedRowEchelon` of Mathlib. -/
theorem isReducedEchelon_iff (A : Matrix (Fin m) (Fin n) K) :
    IsReducedEchelon A ↔ A.IsReducedRowEchelon :=
  Iff.rfl

/-- For a system `A x = b` with `A` in echelon form, the unknown `x_j` is a pivot variable when the
column `j` of `A` is a pivot column, and a free variable when it is not. -/
@[book "def:free-variable"]
def IsFreeVariable (A : Matrix (Fin m) (Fin n) K) (j : Fin n) : Prop :=
  ¬ IsPivotColumn A j

/-! ### The augmented matrix -/

/-- The augmented matrix `[A | b]`: the matrix `A` with the column `b` added on the right. -/
@[book "def:augmented-matrix"]
def augment (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) : Matrix (Fin m) (Fin (n + 1)) K :=
  Matrix.of fun i => Fin.snoc (α := fun _ => K) (A i) (b i)

theorem augment_mulVec (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (y : Fin (n + 1) → K) :
    augment A b *ᵥ y = A *ᵥ Fin.init y + y (Fin.last n) • b := by
  funext i
  simp only [mulVec, dotProduct, augment, of_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.init]
  ring

theorem augment_mulVec_snoc (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (x : Fin n → K) :
    augment A b *ᵥ Fin.snoc (α := fun _ => K) x (-1) = A *ᵥ x - b := by
  rw [augment_mulVec, Fin.init_snoc, Fin.snoc_last, neg_one_smul, sub_eq_add_neg]

/-- A row operation on the augmented matrix [A | b] does not change the solution set of Ax = b. So
row-equivalent augmented matrices give systems with the same solutions. -/
@[book "thm:row-operations-preserve"]
theorem solutions_iff_of_rowEquivalent {A A' : Matrix (Fin m) (Fin n) K} {b b' : Fin m → K}
    (h : (augment A b).RowEquivalent (augment A' b')) (x : Fin n → K) :
    A *ᵥ x = b ↔ A' *ᵥ x = b' := by
  obtain ⟨g, hg⟩ := h
  have key : A' *ᵥ x - b' = (g : Matrix (Fin m) (Fin m) K) *ᵥ (A *ᵥ x - b) := by
    rw [← augment_mulVec_snoc, ← augment_mulVec_snoc, mulVec_mulVec, ← hg]
    rfl
  constructor
  · intro h0
    rw [← sub_eq_zero, key, sub_eq_zero.2 h0, mulVec_zero]
  · intro h0
    have h1 : (g : Matrix (Fin m) (Fin m) K) *ᵥ (A *ᵥ x - b) = 0 := by
      rw [← key, sub_eq_zero.2 h0]
    have h2 := congrArg (fun v => ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ v) h1
    simp only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at h2
    exact sub_eq_zero.1 h2

/-! ### Elimination

The elimination works column by column. After the first `k` columns it has an invertible
matrix `E` and a number `r` of pivots such that `E * A` restricted to these columns is in
reduced echelon form, with its first `r` rows the rows with a pivot. The next column `c` of
`E * A` either is zero from row `r` down, and then nothing changes, or has an entry not zero at
some row `i₀ ≥ r`. In the second case the matrix `colOp i₀ _` clears the column outside
`i₀` and scales the entry at `i₀` to one, and a swap moves row `i₀` to row `r`. -/

/-- The matrix equal to the identity matrix outside column `i`, whose column `i` is `u`. -/
def colOp (i : Fin m) (u : Fin m → K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun a b => if b = i then u a else if a = b then 1 else 0

@[simp] theorem colOp_apply_self (i : Fin m) (u : Fin m → K) (a : Fin m) :
    colOp i u a i = u a := by
  simp [colOp]

theorem colOp_apply_of_ne {i b : Fin m} (hb : b ≠ i) (u : Fin m → K) (a : Fin m) :
    colOp i u a b = if a = b then 1 else 0 := by
  simp [colOp, hb]

theorem colOp_mulVec_apply (i : Fin m) (u v : Fin m → K) (a : Fin m) :
    (colOp i u *ᵥ v) a = (if a = i then 0 else v a) + u a * v i := by
  have h : ∀ b, colOp i u a b * v b =
      (if b = i then u a * v i else 0) + (if b = a then (if a = i then 0 else v a) else 0) := by
    intro b
    by_cases hb : b = i
    · subst hb
      by_cases hab : a = b
      · subst hab
        simp
      · simp [Ne.symm hab]
    · by_cases hab : b = a
      · subst hab
        simp [colOp, hb]
      · simp [colOp, hb, Ne.symm hab, hab]
  simp only [mulVec, dotProduct, h, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

theorem colOp_mul_colOp (i : Fin m) (w u : Fin m → K) :
    colOp i w * colOp i u = colOp i (colOp i w *ᵥ u) := by
  ext a b
  have h : (colOp i w * colOp i u) a b = (colOp i w *ᵥ fun k => colOp i u k b) a := rfl
  rw [h]
  by_cases hb : b = i
  · subst hb
    simp only [colOp_apply_self]
  · have hib : i ≠ b := Ne.symm hb
    simp only [colOp_mulVec_apply, colOp_apply_of_ne hb]
    by_cases hai : a = i
    · subst hai
      simp [hib]
    · simp [hai, hib]

theorem colOp_single (i : Fin m) : colOp i (Pi.single i (1 : K)) = 1 := by
  ext a b
  by_cases hb : b = i
  · subst hb
    rw [colOp_apply_self, Pi.single_apply, Matrix.one_apply]
  · rw [colOp_apply_of_ne hb, Matrix.one_apply]

/-- The column that clears a vector `u` outside `i` and scales `u i` to one. -/
def pivotVec (i : Fin m) (u : Fin m → K) : Fin m → K :=
  fun a => if a = i then (u i)⁻¹ else -u a / u i

theorem colOp_pivotVec_mulVec {i : Fin m} {u : Fin m → K} (hu : u i ≠ 0) :
    colOp i (pivotVec i u) *ᵥ u = Pi.single i 1 := by
  funext a
  rw [colOp_mulVec_apply, Pi.single_apply]
  by_cases h : a = i
  · subst h
    simp [pivotVec, hu]
  · have h2 : -u a / u i * u i = -u a := div_mul_cancel₀ _ hu
    simp only [pivotVec, h, ↓reduceIte, h2, add_neg_cancel]

theorem colOp_mulVec_pivotVec {i : Fin m} {u : Fin m → K} (hu : u i ≠ 0) :
    colOp i u *ᵥ pivotVec i u = Pi.single i 1 := by
  funext a
  rw [colOp_mulVec_apply, Pi.single_apply]
  by_cases h : a = i
  · subst h
    simp [pivotVec, hu]
  · have hp1 : pivotVec i u i = (u i)⁻¹ := by simp [pivotVec]
    have hp2 : pivotVec i u a = -u a / u i := by simp [pivotVec, h]
    simp only [h, ↓reduceIte, hp1, hp2]
    ring

/-- The invertible matrix that clears `u` outside `i` and scales `u i` to one. -/
def pivotGL (i : Fin m) (u : Fin m → K) (hu : u i ≠ 0) : GL (Fin m) K where
  val := colOp i (pivotVec i u)
  inv := colOp i u
  val_inv := by rw [colOp_mul_colOp, colOp_pivotVec_mulVec hu, colOp_single]
  inv_val := by rw [colOp_mul_colOp, colOp_mulVec_pivotVec hu, colOp_single]

theorem pivotGL_mulVec_self {i : Fin m} {u : Fin m → K} (hu : u i ≠ 0) :
    (pivotGL i u hu : Matrix (Fin m) (Fin m) K) *ᵥ u = Pi.single i 1 :=
  colOp_pivotVec_mulVec hu

theorem pivotGL_mulVec_of_eq_zero {i : Fin m} {u v : Fin m → K} (hu : u i ≠ 0) (hv : v i = 0) :
    (pivotGL i u hu : Matrix (Fin m) (Fin m) K) *ᵥ v = v := by
  funext a
  change (colOp i (pivotVec i u) *ᵥ v) a = v a
  rw [colOp_mulVec_apply, hv, mul_zero, add_zero]
  by_cases h : a = i
  · simp only [h, ↓reduceIte, hv]
  · simp only [h, ↓reduceIte]

theorem swap_mulVec_of_eq_zero {i j : Fin m} {v : Fin m → K} (hi : v i = 0) (hj : v j = 0) :
    Matrix.swap K i j *ᵥ v = v := by
  rw [swap_mulVec]
  funext a
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [hj, h1, hi]
  · rw [hi, h2, hj]
  · rfl

theorem swap_mulVec_single (i j : Fin m) :
    Matrix.swap K i j *ᵥ Pi.single j (1 : K) = Pi.single i 1 := by
  rw [swap_mulVec]
  funext a
  simp only [Function.comp_apply, Pi.single_apply, Equiv.swap_apply_eq_iff,
    Equiv.swap_apply_right]

/-- One step of elimination: clear the column `c` outside `i₀`, scale `c i₀` to one, and move
row `i₀` to row `i`. -/
def stepGL (i i₀ : Fin m) (c : Fin m → K) (hc : c i₀ ≠ 0) : GL (Fin m) K :=
  GeneralLinearGroup.swap K i i₀ * pivotGL i₀ c hc

theorem stepGL_mulVec_of_eq_zero {i i₀ : Fin m} {c v : Fin m → K} (hc : c i₀ ≠ 0)
    (hvi : v i = 0) (hv0 : v i₀ = 0) :
    (stepGL i i₀ c hc : Matrix (Fin m) (Fin m) K) *ᵥ v = v := by
  rw [stepGL, Units.val_mul, ← mulVec_mulVec, pivotGL_mulVec_of_eq_zero hc hv0]
  exact swap_mulVec_of_eq_zero hvi hv0

theorem stepGL_mulVec_self (i i₀ : Fin m) (c : Fin m → K) (hc : c i₀ ≠ 0) :
    (stepGL i i₀ c hc : Matrix (Fin m) (Fin m) K) *ᵥ c = Pi.single i 1 := by
  rw [stepGL, Units.val_mul, ← mulVec_mulVec, pivotGL_mulVec_self]
  exact swap_mulVec_single i i₀

/-- The matrix without its last column. -/
def initCols (R : Matrix (Fin m) (Fin (n + 1)) K) : Matrix (Fin m) (Fin n) K :=
  R.submatrix id Fin.castSucc

omit [Field K] in
@[simp] theorem initCols_apply (R : Matrix (Fin m) (Fin (n + 1)) K) (i : Fin m) (j : Fin n) :
    initCols R i j = R i j.castSucc :=
  rfl

theorem initCols_mul (M : Matrix (Fin m) (Fin m) K) (A : Matrix (Fin m) (Fin (n + 1)) K) :
    initCols (M * A) = M * initCols A := by
  ext
  rfl

section Decidable

variable [DecidableEq K]

/-- Elimination on the columns of `A` from left to right. It returns the invertible matrix that
does the elimination and the number of pivots. -/
def rrefAux : (n : ℕ) → Matrix (Fin m) (Fin n) K → GL (Fin m) K × ℕ
  | 0, _ => (1, 0)
  | n + 1, A =>
    let p := rrefAux n (initCols A)
    let c := (p.1 : Matrix (Fin m) (Fin m) K) *ᵥ fun i => A i (Fin.last n)
    match (List.finRange m).find? (fun i => decide (p.2 ≤ i.val ∧ c i ≠ 0)) with
    | none => p
    | some i₀ =>
      if hi : p.2 ≤ i₀.val ∧ c i₀ ≠ 0 then
        (stepGL ⟨p.2, lt_of_le_of_lt hi.1 i₀.2⟩ i₀ c hi.2 * p.1, p.2 + 1)
      else p

/-- The reduced echelon form of a matrix, computed by Gauss-Jordan elimination. -/
def rref (A : Matrix (Fin m) (Fin n) K) : Matrix (Fin m) (Fin n) K :=
  ((rrefAux n A).1 : Matrix (Fin m) (Fin m) K) * A

end Decidable

theorem forall_lt_castSucc {c : Fin n} {P : Fin (n + 1) → Prop} :
    (∀ j < c.castSucc, P j) ↔ ∀ j < c, P j.castSucc := by
  constructor
  · intro h j hj
    exact h _ hj
  · intro h j hj
    have hjc : (j : ℕ) < c := hj
    exact h ⟨j, Nat.lt_trans hjc c.2⟩ hjc

theorem isLeadingEntry_castSucc_iff {R : Matrix (Fin m) (Fin (n + 1)) K} {i : Fin m}
    {c : Fin n} : R.IsLeadingEntry i c.castSucc ↔ (initCols R).IsLeadingEntry i c := by
  unfold Matrix.IsLeadingEntry
  exact and_congr (forall_lt_castSucc (P := fun j => R i j = 0)) Iff.rfl

theorem isLeadingEntry_last_iff {R : Matrix (Fin m) (Fin (n + 1)) K} {i : Fin m} :
    R.IsLeadingEntry i (Fin.last n) ↔
      (∀ c : Fin n, R i c.castSucc = 0) ∧ R i (Fin.last n) ≠ 0 := by
  unfold Matrix.IsLeadingEntry
  exact and_congr ⟨fun h c => h _ (Fin.castSucc_lt_last c), fun h j hj => h ⟨j, hj⟩⟩ Iff.rfl

theorem col_eq_single {R : Matrix (Fin m) (Fin n) K} (hR : R.IsReducedRowEchelon) {i : Fin m}
    {c : Fin n} (hc : R.IsLeadingEntry i c) : (fun k => R k c) = Pi.single i 1 := by
  funext k
  rw [Pi.single_apply]
  split_ifs with hk
  · subst hk
    exact hR.eq_one hc
  · exact hR.eq_zero_of_ne_of_isLeadingEntry hk hc

theorem isReducedRowEchelon_initCols {R : Matrix (Fin m) (Fin (n + 1)) K}
    (hR : R.IsReducedRowEchelon) : (initCols R).IsReducedRowEchelon where
  isRowEchelon := by
    intro i₁ i₂ hlt j₂ hj
    exact hR.isRowEchelon hlt ((forall_lt_castSucc (P := fun j => R i₁ j = 0)).2 hj)
  eq_one := by
    intro i c hc
    exact hR.eq_one (isLeadingEntry_castSucc_iff.2 hc)
  eq_zero := by
    intro i₁ i₂ c hlt hc
    exact hR.eq_zero hlt (isLeadingEntry_castSucc_iff.2 hc)

theorem isReducedRowEchelon_of_initCols {R : Matrix (Fin m) (Fin (n + 1)) K}
    (h0 : (initCols R).IsReducedRowEchelon)
    (h1 : ∀ i₁ i₂ : Fin m, i₁ < i₂ → (∀ c : Fin n, R i₁ c.castSucc = 0) →
      R i₂ (Fin.last n) = 0)
    (h2 : ∀ i : Fin m, (∀ c : Fin n, R i c.castSucc = 0) → R i (Fin.last n) ≠ 0 →
      R i (Fin.last n) = 1 ∧ ∀ i' < i, R i' (Fin.last n) = 0) :
    R.IsReducedRowEchelon where
  isRowEchelon := by
    intro i₁ i₂ hlt j hj
    induction j using Fin.lastCases with
    | last => exact h1 i₁ i₂ hlt fun c => hj _ (Fin.castSucc_lt_last c)
    | cast c =>
      exact h0.isRowEchelon hlt (fun j hj' => hj _ hj' : ∀ j < c, initCols R i₁ j = 0)
  eq_one := by
    intro i c hc
    induction c using Fin.lastCases with
    | last =>
      obtain ⟨hz, hne⟩ := isLeadingEntry_last_iff.1 hc
      exact (h2 i hz hne).1
    | cast c => exact h0.eq_one (isLeadingEntry_castSucc_iff.1 hc)
  eq_zero := by
    intro i₁ i₂ c hlt hc
    induction c using Fin.lastCases with
    | last =>
      obtain ⟨hz, hne⟩ := isLeadingEntry_last_iff.1 hc
      exact (h2 i₂ hz hne).2 i₁ hlt
    | cast c => exact h0.eq_zero hlt (isLeadingEntry_castSucc_iff.1 hc)

/-- The invariant of elimination: `R` is in reduced echelon form, its rows from `r` down are
zero, and its first `r` rows have a pivot. -/
def ElimInv (R : Matrix (Fin m) (Fin n) K) (r : ℕ) : Prop :=
  R.IsReducedRowEchelon ∧ r ≤ m ∧ (∀ i : Fin m, r ≤ i → ∀ j, R i j = 0) ∧
    ∀ i : Fin m, (i : ℕ) < r → ∃ c, R.IsLeadingEntry i c

theorem ElimInv.le_of_zero {R : Matrix (Fin m) (Fin n) K} {r : ℕ} (h : ElimInv R r)
    {i : Fin m} (hz : ∀ j, R i j = 0) : r ≤ i := by
  by_contra hlt
  obtain ⟨c, hc⟩ := h.2.2.2 i (not_le.1 hlt)
  exact hc.2 (hz c)

theorem elimInv_snoc {R : Matrix (Fin m) (Fin (n + 1)) K} {r : ℕ} (h : ElimInv (initCols R) r)
    (hlast : ∀ i : Fin m, r ≤ i → R i (Fin.last n) = 0) : ElimInv R r := by
  obtain ⟨h0, hrm, hz, hl⟩ := h
  have hge : ∀ i : Fin m, (∀ c : Fin n, R i c.castSucc = 0) → r ≤ i :=
    fun i hi => ElimInv.le_of_zero ⟨h0, hrm, hz, hl⟩ hi
  refine ⟨isReducedRowEchelon_of_initCols h0 ?_ ?_, hrm, ?_, ?_⟩
  · intro i₁ i₂ hlt hi
    exact hlast i₂ (le_trans (hge i₁ hi) (Fin.lt_def.1 hlt).le)
  · intro i hi hne
    exact absurd (hlast i (hge i hi)) hne
  · intro i hi j
    induction j using Fin.lastCases with
    | last => exact hlast i hi
    | cast c => exact hz i hi c
  · intro i hi
    obtain ⟨c, hc⟩ := hl i hi
    exact ⟨c.castSucc, isLeadingEntry_castSucc_iff.2 hc⟩

theorem elimInv_snoc_single {R : Matrix (Fin m) (Fin (n + 1)) K} {r : ℕ} (hr : r < m)
    (h : ElimInv (initCols R) r)
    (hlast : ∀ i : Fin m, R i (Fin.last n) = (Pi.single (⟨r, hr⟩ : Fin m) (1 : K) : Fin m → K) i) :
    ElimInv R (r + 1) := by
  obtain ⟨h0, hrm, hz, hl⟩ := h
  have hge : ∀ i : Fin m, (∀ c : Fin n, R i c.castSucc = 0) → r ≤ i :=
    fun i hi => ElimInv.le_of_zero ⟨h0, hrm, hz, hl⟩ hi
  have hne : ∀ i : Fin m, (i : ℕ) ≠ r → R i (Fin.last n) = 0 := by
    intro i hi
    have hir : i ≠ ⟨r, hr⟩ := fun he => hi (congrArg Fin.val he)
    rw [hlast]
    exact Pi.single_eq_of_ne hir _
  have hone : R ⟨r, hr⟩ (Fin.last n) = 1 := by
    rw [hlast, Pi.single_eq_same]
  refine ⟨isReducedRowEchelon_of_initCols h0 ?_ ?_, hr, ?_, ?_⟩
  · intro i₁ i₂ hlt hi
    exact hne i₂ (lt_of_le_of_lt (hge i₁ hi) (Fin.lt_def.1 hlt)).ne'
  · intro i hi hi0
    have hir : (i : ℕ) = r := by
      by_contra hir
      exact hi0 (hne i hir)
    have hieq : i = ⟨r, hr⟩ := Fin.ext hir
    subst hieq
    exact ⟨hone, fun i' hi' => hne i' (Fin.lt_def.1 hi').ne⟩
  · intro i hi j
    induction j using Fin.lastCases with
    | last => exact hne i (by omega)
    | cast c => exact hz i (by omega) c
  · intro i hi
    by_cases hir : (i : ℕ) < r
    · obtain ⟨c, hc⟩ := hl i hir
      exact ⟨c.castSucc, isLeadingEntry_castSucc_iff.2 hc⟩
    · have hieq : i = ⟨r, hr⟩ := Fin.ext (show (i : ℕ) = r by omega)
      subst hieq
      refine ⟨Fin.last n, isLeadingEntry_last_iff.2 ⟨fun c => hz _ le_rfl c, ?_⟩⟩
      rw [hone]
      exact one_ne_zero

theorem elimInv_step {A : Matrix (Fin m) (Fin (n + 1)) K} {E : GL (Fin m) K} {r : ℕ}
    {i₀ : Fin m} (h : ElimInv ((E : Matrix (Fin m) (Fin m) K) * initCols A) r) (hri : r ≤ i₀)
    (hr : r < m) (hci : ((E : Matrix (Fin m) (Fin m) K) *ᵥ fun i => A i (Fin.last n)) i₀ ≠ 0) :
    ElimInv (((stepGL ⟨r, hr⟩ i₀ ((E : Matrix (Fin m) (Fin m) K) *ᵥ fun i => A i (Fin.last n))
      hci * E : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * A) (r + 1) := by
  have hzero := h.2.2.1
  refine elimInv_snoc_single hr ?_ ?_
  · convert h using 1
    ext k j
    rw [initCols_mul, Units.val_mul, Matrix.mul_assoc]
    exact congrFun (stepGL_mulVec_of_eq_zero hci (i := ⟨r, hr⟩)
      (v := fun k => ((E : Matrix (Fin m) (Fin m) K) * initCols A) k j)
      (hzero ⟨r, hr⟩ le_rfl j) (hzero i₀ hri j)) k
  · intro i
    rw [Units.val_mul, Matrix.mul_assoc]
    exact congrFun (stepGL_mulVec_self ⟨r, hr⟩ i₀ _ hci) i

section Decidable

variable [DecidableEq K]

theorem rrefAux_spec : ∀ (n : ℕ) (A : Matrix (Fin m) (Fin n) K),
    ElimInv (((rrefAux n A).1 : Matrix (Fin m) (Fin m) K) * A) (rrefAux n A).2
  | 0, _ => by
    simp only [rrefAux]
    refine ⟨⟨?_, ?_, ?_⟩, Nat.zero_le _, fun _ _ j => j.elim0, fun _ hi => absurd hi
      (Nat.not_lt_zero _)⟩
    · intro _ _ _ j
      exact j.elim0
    · intro _ c
      exact c.elim0
    · intro _ _ c
      exact c.elim0
  | n + 1, A => by
    have ih := rrefAux_spec n (initCols A)
    simp only [rrefAux]
    split
    · next h =>
      refine elimInv_snoc (by rwa [initCols_mul]) fun i hi => ?_
      have := List.find?_eq_none.1 h i (List.mem_finRange i)
      simp only [decide_eq_true_eq, ne_eq, not_and, not_not] at this
      exact this hi
    · next i₀ h =>
      split
      · next hi => exact elimInv_step ih hi.1 (lt_of_le_of_lt hi.1 i₀.2) hi.2
      · next hi =>
        exfalso
        have := List.find?_some h
        simp only [decide_eq_true_eq] at this
        exact hi this

/-- Every matrix is row-equivalent to a matrix in reduced echelon form.

This half says that `rref A` is in reduced echelon form; `rowEquivalent_rref` is the other
half. -/
@[book "thm:rref-exists"]
theorem rref_isReducedRowEchelon (A : Matrix (Fin m) (Fin n) K) :
    (rref A).IsReducedRowEchelon :=
  (rrefAux_spec n A).1

/-- Every matrix is row-equivalent to a matrix in reduced echelon form.

This half says that `A` is row-equivalent to `rref A`. -/
@[book "thm:rref-exists"]
theorem rowEquivalent_rref (A : Matrix (Fin m) (Fin n) K) : A.RowEquivalent (rref A) :=
  ⟨(rrefAux n A).1, rfl⟩

end Decidable

/-! ### Uniqueness of the reduced echelon form -/

theorem exists_mulVec_eq {T : Matrix (Fin m) (Fin n) K} (hT : T.IsReducedRowEchelon)
    (u : Fin m → K) (hu : ∀ i, (∀ c, T i c = 0) → u i = 0) : ∃ y, T *ᵥ y = u := by
  have h1 : ∀ i, ∃ y, T *ᵥ y = Pi.single i (u i) := by
    intro i
    by_cases hz : ∀ c, T i c = 0
    · exact ⟨0, by rw [mulVec_zero, hu i hz, Pi.single_zero]⟩
    · push Not at hz
      obtain ⟨c₀, hc₀⟩ := hz
      have hne : T i ≠ 0 := fun h0 => hc₀ (congrFun h0 c₀)
      obtain ⟨c, hc⟩ := row_ne_zero_iff_exists_isLeadingEntry.1 hne
      refine ⟨u i • Pi.single c 1, ?_⟩
      have hcol : T.col c = Pi.single i 1 := col_eq_single hT hc
      rw [mulVec_smul, mulVec_single_one, hcol]
      funext k
      simp [Pi.single_apply]
  choose y hy using h1
  refine ⟨∑ i, y i, ?_⟩
  rw [mulVec_sum]
  simp only [hy]
  exact Finset.univ_sum_single u

theorem last_eq_zero {R : Matrix (Fin m) (Fin (n + 1)) K} (hR : R.IsRowEchelon)
    {i₁ i₂ : Fin m} (hlt : i₁ < i₂) (hz : ∀ c : Fin n, R i₁ c.castSucc = 0) :
    R i₂ (Fin.last n) = 0 :=
  hR hlt (fun j hj => hz ⟨j, hj⟩ : ∀ j < Fin.last n, R i₁ j = 0)

theorem eq_of_isReducedRowEchelon : ∀ (n : ℕ) (R S : Matrix (Fin m) (Fin n) K)
    (g : GL (Fin m) K), R.IsReducedRowEchelon → S.IsReducedRowEchelon →
    (g : Matrix (Fin m) (Fin m) K) * R = S → R = S
  | 0, _, _, _, _, _, _ => by
    ext _ j
    exact j.elim0
  | n + 1, R, S, g, hR, hS, hg => by
    have hT : initCols R = initCols S :=
      eq_of_isReducedRowEchelon n _ _ g (isReducedRowEchelon_initCols hR)
        (isReducedRowEchelon_initCols hS) (by rw [← initCols_mul, hg])
    have hTS : ∀ (i : Fin m) (c : Fin n), S i c.castSucc = R i c.castSucc :=
      fun i c => (congrFun (congrFun hT i) c).symm
    have hgT : (g : Matrix (Fin m) (Fin m) K) * initCols R = initCols R := by
      rw [← initCols_mul, hg, hT]
    have hgT' : ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * initCols R =
        initCols R := by
      conv_lhs => rw [← hgT]
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hgu : (g : Matrix (Fin m) (Fin m) K) *ᵥ (fun i => R i (Fin.last n)) =
        fun i => S i (Fin.last n) := by
      rw [← hg]
      rfl
    have hgw : ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ
        (fun i => S i (Fin.last n)) = fun i => R i (Fin.last n) := by
      rw [← hgu, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    have huw : (fun i => R i (Fin.last n)) = fun i => S i (Fin.last n) := by
      by_cases hu : ∀ i, (∀ c, initCols R i c = 0) → R i (Fin.last n) = 0
      · obtain ⟨y, hy⟩ := exists_mulVec_eq (isReducedRowEchelon_initCols hR) _ hu
        rw [← hgu, ← hy, mulVec_mulVec, hgT]
      · by_cases hw : ∀ i, (∀ c, initCols R i c = 0) → S i (Fin.last n) = 0
        · obtain ⟨y, hy⟩ := exists_mulVec_eq (isReducedRowEchelon_initCols hR) _ hw
          rw [← hgw, ← hy, mulVec_mulVec, hgT']
        · push Not at hu hw
          obtain ⟨i, hzi, hui⟩ := hu
          obtain ⟨i', hzi', hwi'⟩ := hw
          have hli : R.IsLeadingEntry i (Fin.last n) := isLeadingEntry_last_iff.2 ⟨hzi, hui⟩
          have hli' : S.IsLeadingEntry i' (Fin.last n) :=
            isLeadingEntry_last_iff.2 ⟨fun c => (hTS i' c).trans (hzi' c), hwi'⟩
          rw [col_eq_single hR hli, col_eq_single hS hli']
          rcases lt_trichotomy i i' with h | h | h
          · exact absurd (last_eq_zero hS.isRowEchelon h
              (fun c => (hTS i c).trans (hzi c))) hwi'
          · rw [h]
          · exact absurd (last_eq_zero hR.isRowEchelon h hzi') hui
    ext k j
    induction j using Fin.lastCases with
    | last => exact congrFun huw k
    | cast c => exact congrFun (congrFun hT k) c

/-- A matrix is row-equivalent to exactly one matrix in reduced echelon form. -/
@[book "thm:rref-unique"]
theorem existsUnique_rowEquivalent_isReducedRowEchelon (A : Matrix (Fin m) (Fin n) K) :
    ∃! R : Matrix (Fin m) (Fin n) K, R.IsReducedRowEchelon ∧ A.RowEquivalent R := by
  classical
  refine ⟨rref A, ⟨rref_isReducedRowEchelon A, rowEquivalent_rref A⟩, ?_⟩
  rintro R ⟨hR, hAR⟩
  obtain ⟨g, hg⟩ := (rowEquivalent_rref A).symm.trans hAR
  exact (eq_of_isReducedRowEchelon n _ _ g (rref_isReducedRowEchelon A) hR hg).symm

/-! ### Rank -/

section Decidable

variable [DecidableEq K]

theorem rank_eq_card_of_isRowEchelon {R : Matrix (Fin m) (Fin n) K} (hR : R.IsRowEchelon) :
    R.rank = (Finset.univ.filter fun i => ∃ c, R.IsLeadingEntry i c).card := by
  let l : Fin m → WithTop (Fin n) := fun i =>
    if h : ∃ c, R.IsLeadingEntry i c then ((Classical.choose h : Fin n) : WithTop (Fin n)) else ⊤
  have hl : R.IsPivotedBy l := by
    refine ⟨hR, fun i => ?_⟩
    by_cases h : ∃ c, R.IsLeadingEntry i c
    · have hc := Classical.choose_spec h
      have hli : l i = ((Classical.choose h : Fin n) : WithTop (Fin n)) := by simp [l, h]
      rw [hli]
      refine ⟨fun j hj => hc.1 j (WithTop.coe_lt_coe.1 hj), fun c hc' => ?_⟩
      rw [← WithTop.coe_inj.1 hc']
      exact hc.2
    · have hli : l i = ⊤ := by simp [l, h]
      rw [hli]
      refine ⟨fun j _ => ?_, fun c hc => absurd hc WithTop.top_ne_coe⟩
      by_contra hj
      exact h (row_ne_zero_iff_exists_isLeadingEntry.1 fun h0 => hj (congrFun h0 j))
  rw [hl.rank_eq]
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  by_cases h : ∃ c, R.IsLeadingEntry i c
  · have hli : l i = ((Classical.choose h : Fin n) : WithTop (Fin n)) := by simp [l, h]
    rw [hli]
    exact ⟨fun _ => h, fun _ => WithTop.coe_ne_top⟩
  · have hli : l i = ⊤ := by simp [l, h]
    rw [hli]
    exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

/-- The rank of a matrix A is the number of pivots of its reduced echelon form. -/
@[book "def:rank"]
def pivotRank (A : Matrix (Fin m) (Fin n) K) : ℕ :=
  (Finset.univ.filter fun i => ∃ c, (rref A).IsLeadingEntry i c).card

/-- The rank of `def:rank` is Mathlib's `Matrix.rank`, the dimension of the column space. -/
theorem pivotRank_eq_rank (A : Matrix (Fin m) (Fin n) K) : pivotRank A = A.rank := by
  rw [pivotRank, ← rank_eq_card_of_isRowEchelon (rref_isReducedRowEchelon A).isRowEchelon, rref,
    rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnits_det_units _)]

end Decidable

/-! ### Solution sets -/

/-- The rank and the dimension of the space of solutions of `A *ᵥ x = 0` add up to `n`. The
same count for each linear map is the theorem `Math3.A1.finrank_eq_finrank_ker_add_finrank_range`
of Chapter 6. -/
theorem rank_add_finrank_ker (A : Matrix (Fin m) (Fin n) K) :
    A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun K]

/-- Let A be an m × n matrix of rank r. Then Ax = 0 has n − r special solutions, and each solution
of Ax = 0 is a combination of the special solutions in exactly one way.

In Lean: there are `n - r` solutions `v i` of `A *ᵥ x = 0` such that each solution is a
combination of them with exactly one list of weights.

Partial: The `n - r` solutions form a basis of the null space, but they are not shown to be the
special solutions that elimination produces from the free columns. -/
@[book "thm:rank-nullity"]
theorem special_solutions_basis (A : Matrix (Fin m) (Fin n) K) :
    ∃ v : Fin (n - A.rank) → (Fin n → K), (∀ i, A *ᵥ v i = 0) ∧
      ∀ x, A *ᵥ x = 0 → ∃! c : Fin (n - A.rank) → K, x = ∑ i, c i • v i := by
  have hk : Module.finrank K (LinearMap.ker A.mulVecLin) = n - A.rank := by
    have := rank_add_finrank_ker A
    omega
  let b := Module.finBasisOfFinrankEq K _ hk
  refine ⟨fun i => (b i : Fin n → K), fun i => ?_, fun x hx => ?_⟩
  · rw [← Matrix.mulVecLin_apply]
    exact LinearMap.mem_ker.1 (b i).2
  have hxk : x ∈ LinearMap.ker A.mulVecLin := LinearMap.mem_ker.2 (by simpa using hx)
  refine ⟨b.repr ⟨x, hxk⟩, ?_, fun c hc => ?_⟩
  · have h2 := congrArg Subtype.val (b.sum_repr ⟨x, hxk⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2.symm
  · have h3 : (⟨x, hxk⟩ : LinearMap.ker A.mulVecLin) = ∑ i, c i • b i :=
      Subtype.ext (by simp only [Submodule.coe_sum, Submodule.coe_smul]; exact hc)
    rw [h3, b.repr_sum_self]

/-- Let x_p be one solution of Ax = b. Then the solutions of Ax = b are exactly the vectors
x_p + x_h, where x_h is a solution of Ax = 0. -/
@[book "thm:solution-structure"]
theorem mulVec_eq_iff_exists_add {A : Matrix (Fin m) (Fin n) K} {xp : Fin n → K}
    {b : Fin m → K} (hp : A *ᵥ xp = b) (x : Fin n → K) :
    A *ᵥ x = b ↔ ∃ xh, A *ᵥ xh = 0 ∧ x = xp + xh := by
  constructor
  · intro hx
    exact ⟨x - xp, by rw [mulVec_sub, hx, hp, sub_self], by abel⟩
  · rintro ⟨xh, hh, rfl⟩
    rw [mulVec_add, hp, hh, add_zero]

/-- The system Ax = b has a solution if and only if rank [A | b] = rank A. -/
@[book "cor:consistency"]
theorem exists_mulVec_eq_iff_rank_augment (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    (∃ x, A *ᵥ x = b) ↔ (augment A b).rank = A.rank := by
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.range (augment A b).mulVecLin := by
    intro v hv
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hv
    refine LinearMap.mem_range.2 ⟨Fin.snoc (α := fun _ => K) x 0, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, augment_mulVec, Fin.init_snoc, Fin.snoc_last,
      zero_smul, add_zero]
  constructor
  · rintro ⟨x, hx⟩
    have heq : LinearMap.range (augment A b).mulVecLin = LinearMap.range A.mulVecLin := by
      refine le_antisymm ?_ hle
      intro v hv
      obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hv
      refine LinearMap.mem_range.2 ⟨Fin.init y + y (Fin.last n) • x, ?_⟩
      rw [mulVecLin_apply, mulVecLin_apply, augment_mulVec, mulVec_add, mulVec_smul, hx]
    rw [Matrix.rank, Matrix.rank, heq]
  · intro h
    have heq := Submodule.eq_of_le_of_finrank_eq hle h.symm
    have hinit : Fin.init (Pi.single (Fin.last n) (1 : K) : Fin (n + 1) → K) = 0 := by
      funext j
      simp [Fin.init, (Fin.castSucc_lt_last j).ne]
    have hb : b ∈ LinearMap.range (augment A b).mulVecLin := by
      refine LinearMap.mem_range.2 ⟨Pi.single (Fin.last n) 1, ?_⟩
      rw [mulVecLin_apply, augment_mulVec, hinit, mulVec_zero, Pi.single_eq_same, one_smul,
        zero_add]
    rw [← heq] at hb
    obtain ⟨x, hx⟩ := LinearMap.mem_range.1 hb
    exact ⟨x, hx⟩

/-- Over the real numbers, a linear system has no solution, exactly one solution, or infinitely
many solutions.

In Lean the field is any infinite field, such as `ℝ`. -/
@[book "cor:three-cases"]
theorem solutions_trichotomy [Infinite K] (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    (∀ x, A *ᵥ x ≠ b) ∨ (∃! x, A *ᵥ x = b) ∨ {x | A *ᵥ x = b}.Infinite := by
  by_cases h : ∃ x, A *ᵥ x = b
  · obtain ⟨xp, hp⟩ := h
    by_cases hk : ∃ v, v ≠ 0 ∧ A *ᵥ v = 0
    · obtain ⟨v, hv, hAv⟩ := hk
      refine Or.inr (Or.inr (Set.infinite_of_injective_forall_mem
        (f := fun t : K => xp + t • v) ?_ ?_))
      · intro s t hst
        exact smul_left_injective K hv (add_left_cancel hst)
      · intro t
        change A *ᵥ (xp + t • v) = b
        rw [mulVec_add, mulVec_smul, hAv, smul_zero, add_zero, hp]
    · refine Or.inr (Or.inl ⟨xp, hp, fun y hy => ?_⟩)
      by_contra hne
      exact hk ⟨y - xp, sub_ne_zero.2 hne, by rw [mulVec_sub, hy, hp, sub_self]⟩
  · push Not at h
    exact Or.inl h

/-- A homogeneous system with more unknowns than equations has a solution other than 0. -/
@[book "cor:more-unknowns"]
theorem exists_ne_zero_mulVec_eq_zero (A : Matrix (Fin m) (Fin n) K) (h : m < n) :
    ∃ x, x ≠ 0 ∧ A *ᵥ x = 0 := by
  have hk : LinearMap.ker A.mulVecLin ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fin_fun K, Module.finrank_fin_fun K]
    exact h)
  obtain ⟨x, hx, hne⟩ := (Submodule.ne_bot_iff _).1 hk
  exact ⟨x, hne, by simpa using hx⟩

/-! ### Operation counts -/

/-- The arithmetic operations of forward elimination on an `n × n` system, right side included.
A step with `j` rows below the pivot costs `j(2j + 3)`: per row one division for the
multiplier, then a multiplication and a subtraction for each of the `j` entries right of the
pivot and for the right side. -/
def forwardOps (n : ℕ) : ℕ :=
  ∑ j ∈ range n, j * (2 * j + 3)

/-- The arithmetic operations of back substitution on an `n × n` triangular system: the unknown
with `k` known unknowns after it costs `k` multiplications, `k` subtractions and a division. -/
def backOps (n : ℕ) : ℕ :=
  ∑ k ∈ range n, (2 * k + 1)

theorem forwardOps_succ (n : ℕ) : forwardOps (n + 1) = forwardOps n + n * (2 * n + 3) :=
  sum_range_succ _ _

theorem six_mul_forwardOps (n : ℕ) : 6 * forwardOps n = (n - 1) * n * (4 * n + 7) := by
  induction n with
  | zero => simp [forwardOps]
  | succ k ih =>
    rw [forwardOps_succ, mul_add, ih]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Forward elimination on an n × n system, right side included, uses (n − 1)n(4n + 7)/6
arithmetic operations when no pivot is zero, and back substitution uses n².

This is the count of forward elimination; `backOps_eq` is the count of back substitution. -/
@[book "prop:elimination-count"]
theorem forwardOps_eq (n : ℕ) : forwardOps n = (n - 1) * n * (4 * n + 7) / 6 := by
  rw [← six_mul_forwardOps, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]

/-- Forward elimination on an n × n system, right side included, uses (n − 1)n(4n + 7)/6
arithmetic operations when no pivot is zero, and back substitution uses n².

This is the count of back substitution; `forwardOps_eq` is the count of forward elimination. -/
@[book "prop:elimination-count"]
theorem backOps_eq (n : ℕ) : backOps n = n ^ 2 := by
  induction n with
  | zero => simp [backOps]
  | succ k ih =>
    rw [backOps, sum_range_succ, ← backOps, ih]
    ring

/-! ### Examples -/

/-- info: !![1, 0, 0, 1; 0, 1, 0, 2; 0, 0, 1, 3] -/
#guard_msgs in
#eval rref !![(1 : ℚ), 1, 1, 6; 2, 1, -1, 1; 1, -1, 2, 5]

/-- info: !![1, 3, 0, 2, 1; 0, 0, 1, 3, 2; 0, 0, 0, 0, 0] -/
#guard_msgs in
#eval rref !![(1 : ℚ), 3, 0, 2, 1; 2, 6, 1, 7, 4; 1, 3, 2, 8, 5]

end Math3.A1
