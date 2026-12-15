/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Math3.A1.Ch05Dimension
import Math3.A1.Ch06LinearMaps

/-!
# A1 Chapter 11: Least squares

This module states and proves the results of Chapter 11 of the volume A1. A matrix is
`A : Mat m n`, a vector is `Vec n`, and lengths are the `length` of Chapter 1.

* `residual A b x` is `b - A x`, and `IsLeastSquares A b x̂` says that the residual of `x̂` is as
  short as possible. The projection `colProj A b` of `b` on the column space is Mathlib's
  `Submodule.starProjection` in `EuclideanSpace ℝ (Fin m)`.
* The least squares solutions are the solutions of the `normalEquations`, `Aᵀ A x = Aᵀ b`. They
  always exist, they differ by vectors of `N(A)`, and they are unique when the columns of `A` are
  independent. The matrix `Aᵀ A` has the null space and the rank of `A`.
* `det (Aᵀ A)` is the square of the product of the diagonal of `R` in `A = Q R`.
* Fitting: the regression line `IsRegressionLine t y c d` and its formulas with the means, and the
  unique polynomial fit with the matrix `polyMatrix d t`.
* QR: the least squares solution solves `R x̂ = Qᵀ b`.
* Approximation of functions: the sample times `sampleTime N k = 2πk/N`, the sampled cosines and
  sines `cosVec N j` and `sinVec N j`, their orthogonality, the discrete Fourier coefficients
  `fourierA` and `fourierB`, and the best trigonometric polynomial `trigPoly n a b`.
* Conditioning: `stretchMax A` and `stretchMin A` are the largest and least values of
  `‖A x‖ / ‖x‖`, `condNumber A` is their ratio, and it bounds the change of the solution.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Matrix Finset Real

namespace Math3.A1

section LeastSquares

variable {m n : ℕ}

/-! ### Lengths and dot products -/

/-- One length is at most another exactly when the same holds for the squares. -/
theorem length_le_length_iff (u v : Vec m) : length u ≤ length v ↔ u ⬝ᵥ u ≤ v ⬝ᵥ v :=
  Real.sqrt_le_sqrt_iff (dot_self_nonneg v)

/-- The zero vector has length `0`. -/
theorem length_zero : length (0 : Vec m) = 0 :=
  (length_rules (0 : Vec m) 1).2.mpr rfl

/-- A vector has positive length exactly when it is not `0`. -/
theorem length_pos_iff (v : Vec m) : 0 < length v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, (length_rules v 1).2]
  exact and_iff_right (length_nonneg v)

/-- Moving `A` across the dot product: `r · (A x) = (Aᵀ r) · x`. -/
theorem dot_mulVec_eq (A : Mat m n) (r : Vec m) (x : Vec n) :
    r ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ r) ⬝ᵥ x := by
  rw [dotProduct_mulVec, mulVec_transpose]

/-- The square of the length of `r - A y`: `‖r - A y‖² = ‖r‖² - 2 y · (Aᵀ r) + ‖A y‖²`. -/
theorem dot_sub_mulVec (A : Mat m n) (r : Vec m) (y : Vec n) :
    (r - A *ᵥ y) ⬝ᵥ (r - A *ᵥ y) =
      r ⬝ᵥ r - 2 * (y ⬝ᵥ (Aᵀ *ᵥ r)) + (A *ᵥ y) ⬝ᵥ (A *ᵥ y) := by
  have h : r ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (Aᵀ *ᵥ r) := by
    rw [dot_mulVec_eq, dotProduct_comm]
  simp only [sub_dotProduct, dotProduct_sub]
  rw [dotProduct_comm (A *ᵥ y) r, h]
  ring

/-- A vector `r` is orthogonal to the column space of `A` exactly when `Aᵀ r = 0`. -/
theorem transpose_mulVec_eq_zero_iff (A : Mat m n) (r : Vec m) :
    Aᵀ *ᵥ r = 0 ↔ ∀ w ∈ columnSpace A, r ⬝ᵥ w = 0 := by
  constructor
  · intro h w hw
    obtain ⟨x, rfl⟩ := ((mem_columnSpace_iff A w).1).mp hw
    rw [dot_mulVec_eq, h, zero_dotProduct]
  · intro h
    have hw : A *ᵥ (Aᵀ *ᵥ r) ∈ columnSpace A := ((mem_columnSpace_iff A _).1).mpr ⟨_, rfl⟩
    have h0 := h _ hw
    rw [dot_mulVec_eq] at h0
    exact dotProduct_self_eq_zero.mp h0

/-! ### Least squares solutions -/

/-- Let `A` be an `m × n` matrix, `b` a vector of `ℝ^m` and `x` a vector of `ℝ^n`. The residual
of `x` is the vector `r = b - A x` of `ℝ^m`. -/
@[book "def:residual"]
def residual (A : Mat m n) (b : Vec m) (x : Vec n) : Vec m :=
  b - A *ᵥ x

/-- A vector `x̂` of `ℝ^n` is a least squares solution of `A x = b` when its residual is as short
as possible: `‖b - A x̂‖ ≤ ‖b - A x‖` for every `x` in `ℝ^n`. -/
@[book "def:least-squares-solution"]
def IsLeastSquares (A : Mat m n) (b : Vec m) (xh : Vec n) : Prop :=
  ∀ x, length (residual A b xh) ≤ length (residual A b x)

/-- A least squares solution is a point where the norm of the residual in
`EuclideanSpace ℝ (Fin m)` takes its least value. -/
theorem isLeastSquares_iff_isMinOn (A : Mat m n) (b : Vec m) (xh : Vec n) :
    IsLeastSquares A b xh ↔ IsMinOn (fun x => ‖toEuclidean (b - A *ᵥ x)‖) Set.univ xh := by
  simp only [IsLeastSquares, residual, length_eq_norm, isMinOn_univ_iff]

/-- The vector `x̂` is a least squares solution exactly when its residual `r` has `Aᵀ r = 0`. -/
theorem isLeastSquares_iff_transpose_mulVec_residual (A : Mat m n) (b : Vec m) (xh : Vec n) :
    IsLeastSquares A b xh ↔ Aᵀ *ᵥ (b - A *ᵥ xh) = 0 := by
  constructor
  · intro h
    set r := b - A *ᵥ xh with hr
    set g := Aᵀ *ᵥ r with hg
    have key : ∀ s : ℝ, 0 ≤ -2 * s * (g ⬝ᵥ g) + s ^ 2 * ((A *ᵥ g) ⬝ᵥ (A *ᵥ g)) := by
      intro s
      have h1 := (length_le_length_iff _ _).mp (h (xh + s • g))
      have e : residual A b (xh + s • g) = r - A *ᵥ (s • g) := by
        simp only [residual, hr, mulVec_add]
        abel
      rw [e, dot_sub_mulVec] at h1
      simp only [residual, ← hr, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul] at h1
      nlinarith
    set a := g ⬝ᵥ g with ha
    set c := (A *ᵥ g) ⬝ᵥ (A *ᵥ g) with hc
    have hc0 : 0 ≤ c := dot_self_nonneg _
    have ha0 : 0 ≤ a := dot_self_nonneg _
    set s := a / (c + 1) with hs
    have has : a = s * (c + 1) := by
      rw [hs, div_mul_cancel₀]
      linarith
    have h2 := key s
    rw [has] at h2
    have hs2 : s ^ 2 * (c + 2) ≤ 0 := by nlinarith
    have hs0 : s ^ 2 ≤ 0 := by nlinarith [sq_nonneg s]
    have hs' : s = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm hs0 (sq_nonneg s))
    have ha' : a = 0 := by rw [has, hs', zero_mul]
    exact dotProduct_self_eq_zero.mp ha'
  · intro h x
    rw [length_le_length_iff]
    have e : residual A b x = (b - A *ᵥ xh) - A *ᵥ (x - xh) := by
      simp only [residual, mulVec_sub]
      abel
    rw [e, dot_sub_mulVec, h, dotProduct_zero]
    simp only [residual]
    nlinarith [dot_self_nonneg (A *ᵥ (x - xh))]

/-- The normal equations `Aᵀ A x = Aᵀ b` say that the residual `b - A x` has `Aᵀ (b - A x) = 0`. -/
theorem normal_iff_transpose_mulVec_residual (A : Mat m n) (b : Vec m) (x : Vec n) :
    (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b ↔ Aᵀ *ᵥ (b - A *ᵥ x) = 0 := by
  rw [mulVec_sub, sub_eq_zero, mulVec_mulVec, eq_comm]

/-! ### Projection on the column space -/

/-- The column space `C(A)` as a subspace of `EuclideanSpace ℝ (Fin m)`, where Mathlib has the
orthogonal projection. -/
noncomputable def colSpaceE (A : Mat m n) : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  (columnSpace A).comap (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap

/-- The orthogonal projection `p` of `b` on the column space `C(A)`. It is Mathlib's
`Submodule.starProjection` on `colSpaceE A`, read back as a vector of `ℝ^m`. -/
noncomputable def colProj (A : Mat m n) (b : Vec m) : Vec m :=
  ((colSpaceE A).starProjection (toEuclidean b)).ofLp

/-- The inner product of `EuclideanSpace ℝ (Fin m)` is the dot product of the entries. -/
theorem inner_eq_dotProduct (u w : EuclideanSpace ℝ (Fin m)) :
    inner ℝ u w = u.ofLp ⬝ᵥ w.ofLp := by
  simpa using inner_toEuclidean u.ofLp w.ofLp

/-- The projection `p` of `b` on `C(A)` is the only vector of `C(A)` with `b - p` orthogonal to
each vector of `C(A)`. -/
theorem eq_colProj_iff (A : Mat m n) (b v : Vec m) :
    v = colProj A b ↔ v ∈ columnSpace A ∧ ∀ w ∈ columnSpace A, (b - v) ⬝ᵥ w = 0 := by
  constructor
  · rintro rfl
    refine ⟨(colSpaceE A).starProjection_apply_mem (toEuclidean b), fun w hw => ?_⟩
    have h := (colSpaceE A).starProjection_inner_eq_zero (toEuclidean b) (toEuclidean w) hw
    rw [inner_eq_dotProduct] at h
    simpa [colProj] using h
  · rintro ⟨hv, ho⟩
    have h : (colSpaceE A).starProjection (toEuclidean b) = toEuclidean v := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv fun w hw => ?_
      rw [inner_eq_dotProduct]
      simpa using ho w.ofLp hw
    simp [colProj, h]

/-- Let `p` be the orthogonal projection of `b` on `C(A)`. A vector `x̂` is a least squares
solution of `A x = b` exactly when `A x̂ = p`. Least squares solutions exist, and all of them have
the same residual `b - p`, which lies in `C(A)ᗮ`.

In Lean: `b - p` lies in `C(A)ᗮ` means that it is orthogonal to each vector of `C(A)`. -/
@[book "prop:lsq-projection"]
theorem isLeastSquares_iff_eq_colProj (A : Mat m n) (b : Vec m) :
    (∀ xh, IsLeastSquares A b xh ↔ A *ᵥ xh = colProj A b) ∧ (∃ xh, IsLeastSquares A b xh) ∧
      (∀ xh, IsLeastSquares A b xh → residual A b xh = b - colProj A b) ∧
      ∀ w ∈ columnSpace A, Orthogonal (b - colProj A b) w := by
  have hiff : ∀ xh, IsLeastSquares A b xh ↔ A *ᵥ xh = colProj A b := by
    intro xh
    rw [isLeastSquares_iff_transpose_mulVec_residual, transpose_mulVec_eq_zero_iff,
      eq_colProj_iff]
    exact (and_iff_right (((mem_columnSpace_iff A _).1).mpr ⟨xh, rfl⟩)).symm
  have hp := (eq_colProj_iff A b (colProj A b)).mp rfl
  refine ⟨hiff, ?_, fun xh hx => ?_, hp.2⟩
  · obtain ⟨x, hx⟩ := ((mem_columnSpace_iff A _).1).mp hp.1
    exact ⟨x, (hiff x).mpr hx⟩
  · rw [residual, (hiff xh).mp hx]

/-! ### The normal equations -/

/-- Let `A` be an `m × n` matrix and `b` a vector of `ℝ^m`. A vector `x̂` of `ℝ^n` is a least
squares solution of `A x = b` exactly when `Aᵀ A x̂ = Aᵀ b`. -/
@[book "thm:normal-equations"]
theorem isLeastSquares_iff_normal (A : Mat m n) (b : Vec m) (xh : Vec n) :
    IsLeastSquares A b xh ↔ (Aᵀ * A) *ᵥ xh = Aᵀ *ᵥ b := by
  rw [normal_iff_transpose_mulVec_residual, isLeastSquares_iff_transpose_mulVec_residual]

/-- For an `m × n` matrix `A` and a vector `b` of `ℝ^m`, the `n × n` system `Aᵀ A x = Aᵀ b` is
the system of normal equations of `A x = b`. -/
@[book "def:normal-equations"]
def normalEquations (A : Mat m n) (b : Vec m) : LinearSystem ℝ n n :=
  (Aᵀ * A, Aᵀ *ᵥ b)

/-- A solution of the normal equations is a vector `x` with `Aᵀ A x = Aᵀ b`. -/
theorem normalEquations_isSolution_iff (A : Mat m n) (b : Vec m) (x : Vec n) :
    (normalEquations A b).IsSolution x ↔ (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b :=
  Iff.rfl

/-- Let `A` be an `m × n` matrix. Then `N(Aᵀ A) = N(A)` and `rank (Aᵀ A) = rank A`. The `n × n`
matrix `Aᵀ A` is invertible exactly when the columns of `A` are linearly independent. -/
@[book "thm:ata-invertible"]
theorem transpose_mul_self_spec (A : Mat m n) :
    nullSpace (Aᵀ * A) = nullSpace A ∧ (Aᵀ * A).rank = A.rank ∧
      (IsUnit (Aᵀ * A) ↔ LinIndep ℝ A.col) := by
  have hN : nullSpace (Aᵀ * A) = nullSpace A := by
    ext x
    simp only [mem_nullSpace_iff]
    constructor
    · intro h
      have h2 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = 0 := by
        rw [dot_mulVec_eq, mulVec_mulVec, h, zero_dotProduct]
      exact dotProduct_self_eq_zero.mp h2
    · intro h
      rw [← mulVec_mulVec, h, mulVec_zero]
  refine ⟨hN, Matrix.rank_transpose_mul_self A, ?_⟩
  rw [(independence_test A).1, ← hN, ← (independence_test (Aᵀ * A)).1, linIndep_iff]
  exact (invertible_matrix_tfae (Aᵀ * A)).out 1 3

/-- Let `A` be an `m × n` matrix and `b` a vector of `ℝ^m`. The normal equations always have a
solution. If `x̂` is one solution, the set of all least squares solutions is `x̂ + N(A)`. If the
columns of `A` are independent, the least squares solution is unique:
`x̂ = (Aᵀ A)⁻¹ Aᵀ b`, and `A x̂ = A (Aᵀ A)⁻¹ Aᵀ b = p`. -/
@[book "thm:least-squares-unique"]
theorem leastSquares_solutions (A : Mat m n) (b : Vec m) :
    (∃ x, (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b) ∧
      (∀ xh, (Aᵀ * A) *ᵥ xh = Aᵀ *ᵥ b →
        ∀ x, IsLeastSquares A b x ↔ ∃ z ∈ nullSpace A, x = xh + z) ∧
      (LinIndep ℝ A.col → ∀ x, IsLeastSquares A b x ↔ x = ((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ b) ∧
      (LinIndep ℝ A.col → A *ᵥ (((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ b) = (A * (Aᵀ * A)⁻¹ * Aᵀ) *ᵥ b ∧
        A *ᵥ (((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ b) = colProj A b) := by
  have hproj := isLeastSquares_iff_eq_colProj A b
  have hu : LinIndep ℝ A.col → ∀ x, IsLeastSquares A b x ↔ x = ((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ b := by
    intro hA x
    have hd : IsUnit (Aᵀ * A).det :=
      (isUnit_iff_isUnit_det _).mp (((transpose_mul_self_spec A).2.2).mpr hA)
    rw [isLeastSquares_iff_normal]
    constructor
    · intro h
      rw [← mulVec_mulVec, ← h, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
    · rintro rfl
      rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.one_mul]
  refine ⟨?_, fun xh hxh x => ?_, hu, fun hA => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := hproj.2.1
    exact ⟨x, (isLeastSquares_iff_normal A b x).mp hx⟩
  · rw [isLeastSquares_iff_normal]
    have e : (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b ↔ x - xh ∈ nullSpace (Aᵀ * A) := by
      rw [mem_nullSpace_iff, mulVec_sub, hxh, sub_eq_zero]
    rw [e, (transpose_mul_self_spec A).1]
    constructor
    · intro h
      exact ⟨x - xh, h, by abel⟩
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
  · rw [mulVec_mulVec, Matrix.mul_assoc]
  · exact (hproj.1 _).mp ((hu hA _).mpr rfl)

/-- Let `A` be an `m × n` matrix with independent columns `a₁, …, aₙ`. Then `det (Aᵀ A) > 0`, and
`√(det (Aᵀ A))` is the `n`-dimensional volume `r₁₁ ⋯ rₙₙ` of the parallelotope with the edges
`a₁, …, aₙ`. When `m = n` it is `|det A|`.

In Lean: the volume `r₁₁ ⋯ rₙₙ` is the product of the diagonal of `R` for any factorization
`A = Q R` with `Qᵀ Q = I` and `R` upper triangular with a positive diagonal, as Gram-Schmidt gives
in Chapter 10. For `m = n` the matrix is read as a square matrix through `Fin.cast`. -/
@[book "prop:lsq-gram-determinant"]
theorem det_transpose_mul_self_spec (A : Mat m n) (hA : LinIndep ℝ A.col) :
    0 < (Aᵀ * A).det ∧
      (∀ (Q : Mat m n) (R : Mat n n), A = Q * R → Qᵀ * Q = 1 → R.IsUpperTriangular →
        (∀ i, 0 < R i i) → √(Aᵀ * A).det = ∏ i, R i i) ∧
      ∀ h : m = n, √(Aᵀ * A).det = |(A.submatrix (Fin.cast h.symm) id).det| := by
  refine ⟨?_, fun Q R hQR hQ hR hpos => ?_, fun h => ?_⟩
  · have hinj : Function.Injective A.mulVec :=
      LinearMap.ker_eq_bot.mp ((independence_test A).1.mp hA)
    have hpd : (Aᵀ * A).PosDef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self A hinj
    exact hpd.det_pos
  · have hprod : 0 < ∏ i, R i i := Finset.prod_pos fun i _ => hpos i
    have e : (Aᵀ * A).det = (∏ i, R i i) ^ 2 := by
      rw [hQR, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul,
        det_mul, det_transpose, det_of_isUpperTriangular hR, sq]
    rw [e, Real.sqrt_sq hprod.le]
  · subst h
    change √(Aᵀ * A).det = |A.det|
    rw [det_mul, det_transpose, ← sq, Real.sqrt_sq_eq_abs]

/-! ### Fitting lines and polynomials -/

/-- The matrix of the system `c + d tᵢ = yᵢ`: its row `i` is `(1, tᵢ)`. -/
def lineMatrix (t : Vec m) : Mat m 2 :=
  Matrix.of fun i => ![1, t i]

/-- The mean `(v₁ + ⋯ + vₘ) / m` of the entries of a vector. -/
noncomputable def mean (v : Vec m) : ℝ :=
  (∑ i, v i) / m

/-- Let `(t₁, y₁), …, (tₘ, yₘ)` be points of the plane, not all with the same `tᵢ`. The
regression line of the points is the line `y = ĉ + d̂ t` for which `(ĉ, d̂)` is the least squares
solution of the system `c + d tᵢ = yᵢ` for `i = 1, …, m`.

In Lean: `IsRegressionLine t y c d` says that the `tᵢ` are not all equal and that `(c, d)` is a
least squares solution. -/
@[book "def:regression-line"]
def IsRegressionLine (t y : Vec m) (c d : ℝ) : Prop :=
  (∃ i j, t i ≠ t j) ∧ IsLeastSquares (lineMatrix t) y ![c, d]

/-- The regression line of the points `(t₁, y₁), …, (tₘ, yₘ)` passes through the mean point
`(t̄, ȳ)`, and its slope is `d̂ = Σ (tᵢ - t̄)(yᵢ - ȳ) / Σ (tᵢ - t̄)²`, with `ĉ = ȳ - d̂ t̄`. The
residuals `rᵢ = yᵢ - ĉ - d̂ tᵢ` add up to `0`. -/
@[book "prop:regression-line"]
theorem regressionLine_formulas {t y : Vec m} {c d : ℝ} (h : IsRegressionLine t y c d) :
    c + d * mean t = mean y ∧
      d = (∑ i, (t i - mean t) * (y i - mean y)) / ∑ i, (t i - mean t) ^ 2 ∧
      c = mean y - d * mean t ∧ ∑ i, (y i - c - d * t i) = 0 := by
  obtain ⟨⟨i₀, j₀, hij⟩, hls⟩ := h
  have hm : (m : ℝ) ≠ 0 := by
    have : 0 < m := Fin.pos i₀
    positivity
  have hn := (isLeastSquares_iff_transpose_mulVec_residual _ _ _).mp hls
  have hr0 : ∑ i, (y i - c - d * t i) = 0 := by
    have := congrFun hn 0
    simpa [lineMatrix, mulVec, dotProduct, Fin.sum_univ_two, sub_sub] using this
  have hr1 : ∑ i, t i * (y i - c - d * t i) = 0 := by
    have := congrFun hn 1
    simpa [lineMatrix, mulVec, dotProduct, Fin.sum_univ_two, sub_sub, mul_comm] using this
  have hsum : ∑ i, y i - m * c - d * ∑ i, t i = 0 := by
    rw [← hr0, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  have hmean : c + d * mean t = mean y := by
    unfold mean
    field_simp
    linarith
  have key : ∑ i, (t i - mean t) * (y i - mean y) - d * ∑ i, (t i - mean t) ^ 2 =
      ∑ i, t i * (y i - c - d * t i) - mean t * ∑ i, (y i - c - d * t i) := by
    rw [← hmean]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hr0, hr1, mul_zero, sub_zero] at key
  have hpos : 0 < ∑ i, (t i - mean t) ^ 2 := by
    apply Finset.sum_pos' (fun i _ => sq_nonneg _)
    by_cases hi : t i₀ = mean t
    · refine ⟨j₀, Finset.mem_univ _, ?_⟩
      have : t j₀ - mean t ≠ 0 := by
        intro h0
        exact hij (by linarith)
      positivity
    · exact ⟨i₀, Finset.mem_univ _, by have : t i₀ - mean t ≠ 0 := sub_ne_zero.mpr hi; positivity⟩
  refine ⟨hmean, ?_, by linarith, hr0⟩
  rw [eq_div_iff hpos.ne']
  linarith

/-- The `m × (d + 1)` matrix with the rows `(1, tᵢ, …, tᵢ^d)`. -/
def polyMatrix (d : ℕ) (t : Vec m) : Mat m (d + 1) :=
  Matrix.of fun i j => t i ^ (j : ℕ)

/-- If at least `d + 1` of the numbers `t₁, …, tₘ` are different, the `m × (d + 1)` matrix with
the rows `(1, tᵢ, …, tᵢ^d)` has independent columns. Then there is exactly one polynomial of
degree at most `d` that fits the points `(tᵢ, yᵢ)` in least squares.

In Lean: `d + 1` different values are `t (e 0), …, t (e d)` for a map `e`, and a polynomial of
degree at most `d` is the vector of its `d + 1` coefficients. -/
@[book "prop:lsq-vandermonde"]
theorem polyFit_unique (d : ℕ) (t y : Vec m)
    (ht : ∃ e : Fin (d + 1) → Fin m, Function.Injective (t ∘ e)) :
    LinIndep ℝ (polyMatrix d t).col ∧ ∃! c : Vec (d + 1), IsLeastSquares (polyMatrix d t) y c := by
  obtain ⟨e, he⟩ := ht
  have hA : LinIndep ℝ (polyMatrix d t).col := by
    refine (independence_test _).1.mpr ((Submodule.eq_bot_iff _).mpr fun c hc => ?_)
    rw [mem_nullSpace_iff] at hc
    have hV : vandermonde (t ∘ e) *ᵥ c = 0 := by
      ext k
      have := congrFun hc (e k)
      simpa [mulVec, dotProduct, polyMatrix, vandermonde] using this
    exact eq_zero_of_mulVec_eq_zero (det_vandermonde_ne_zero_iff.mpr he) hV
  refine ⟨hA, _, ((leastSquares_solutions _ y).2.2.1 hA _).mpr rfl, fun c hc => ?_⟩
  exact ((leastSquares_solutions _ y).2.2.1 hA c).mp hc

/-! ### Least squares by QR -/

/-- Let `A` be an `m × n` matrix with independent columns, and let `A = Q R` with `Q` of size
`m × n` with orthonormal columns and `R` upper triangular and invertible. The least squares
solution of `A x = b` is the solution of the triangular system `R x̂ = Qᵀ b`.

In Lean: the columns of `Q` are orthonormal when `Qᵀ Q = I`. The proof uses only that `R` is
invertible, so the hypotheses that `R` is triangular and that the columns of `A` are independent
(which follows from `A = Q R`) are left out. -/
@[book "thm:least-squares-qr"]
theorem isLeastSquares_iff_qr (A Q : Mat m n) (R : Mat n n) (b : Vec m) (hQR : A = Q * R)
    (hQ : Qᵀ * Q = 1) (hR : IsUnit R) (xh : Vec n) :
    IsLeastSquares A b xh ↔ R *ᵥ xh = Qᵀ *ᵥ b := by
  rw [isLeastSquares_iff_normal, hQR, transpose_mul]
  have e : Rᵀ * Qᵀ * (Q * R) = Rᵀ * R := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]
  rw [e, ← mulVec_mulVec, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.mpr ((isUnit_transpose R).mpr hR)).eq_iff

/-! ### Conditioning -/

/-- Each matrix stretches vectors by a bounded factor: `‖B x‖ ≤ C ‖x‖` for one `C ≥ 0`. -/
theorem exists_length_mulVec_le (B : Mat m n) :
    ∃ C, 0 ≤ C ∧ ∀ x, length (B *ᵥ x) ≤ C * length x := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ B.mulVecLin ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
  let F := LinearMap.toContinuousLinearMap L
  refine ⟨‖F‖, norm_nonneg _, fun x => ?_⟩
  rw [length_eq_norm, length_eq_norm]
  exact F.le_opNorm (toEuclidean x)

/-- The ratios `‖A x‖ / ‖x‖` for the nonzero vectors `x`. -/
def stretchSet (A : Mat m n) : Set ℝ :=
  {s | ∃ x : Vec n, x ≠ 0 ∧ s = length (A *ᵥ x) / length x}

/-- The largest stretch `σ_max` of `A`: the largest value of `‖A x‖ / ‖x‖`. -/
noncomputable def stretchMax (A : Mat m n) : ℝ :=
  sSup (stretchSet A)

/-- The least stretch `σ_min` of `A`: the least value of `‖A x‖ / ‖x‖`. -/
noncomputable def stretchMin (A : Mat m n) : ℝ :=
  sInf (stretchSet A)

/-- The condition number `κ(A) = σ_max / σ_min`. -/
noncomputable def condNumber (A : Mat m n) : ℝ :=
  stretchMax A / stretchMin A

/-- `‖A x‖ ≤ σ_max ‖x‖` for each `x`. -/
theorem length_mulVec_le_stretchMax (A : Mat m n) (x : Vec n) :
    length (A *ᵥ x) ≤ stretchMax A * length x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [length_zero]
  · obtain ⟨C, -, hC⟩ := exists_length_mulVec_le A
    have hxp := (length_pos_iff x).mpr hx
    have hbdd : BddAbove (stretchSet A) := by
      refine ⟨C, ?_⟩
      rintro s ⟨y, hy, rfl⟩
      rw [div_le_iff₀ ((length_pos_iff y).mpr hy)]
      exact hC y
    have h := le_csSup hbdd ⟨x, hx, rfl⟩
    rwa [div_le_iff₀ hxp] at h

/-- `σ_min ‖x‖ ≤ ‖A x‖` for each `x`. -/
theorem stretchMin_mul_le_length (A : Mat m n) (x : Vec n) :
    stretchMin A * length x ≤ length (A *ᵥ x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [length_zero]
  · have hxp := (length_pos_iff x).mpr hx
    have hbdd : BddBelow (stretchSet A) := by
      refine ⟨0, ?_⟩
      rintro s ⟨y, -, rfl⟩
      exact div_nonneg (length_nonneg _) (length_nonneg _)
    have h := csInf_le hbdd ⟨x, hx, rfl⟩
    rwa [le_div_iff₀ hxp] at h

/-- If the columns of `A` are independent and `ℝⁿ` has a nonzero vector, then `σ_min > 0`. -/
theorem stretchMin_pos (A : Mat m n) (hA : LinIndep ℝ A.col) {x₀ : Vec n} (hx₀ : x₀ ≠ 0) :
    0 < stretchMin A := by
  have hd : IsUnit (Aᵀ * A).det :=
    (isUnit_iff_isUnit_det _).mp (((transpose_mul_self_spec A).2.2).mpr hA)
  have hleft : ∀ x, ((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ (A *ᵥ x) = x := by
    intro x
    rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hd, one_mulVec]
  obtain ⟨C, hC0, hC⟩ := exists_length_mulVec_le ((Aᵀ * A)⁻¹ * Aᵀ)
  have hlow : ∀ x, length x ≤ C * length (A *ᵥ x) := fun x => by
    simpa [hleft] using hC (A *ᵥ x)
  have hCpos : 0 < C := by
    have h1 := hlow x₀
    have h2 := (length_pos_iff x₀).mpr hx₀
    rcases hC0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at h1
      linarith
  have hge : 1 / C ≤ stretchMin A := by
    refine le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_
    rintro s ⟨y, hy, rfl⟩
    rw [div_le_div_iff₀ hCpos ((length_pos_iff y).mpr hy), one_mul, mul_comm]
    exact hlow y
  exact lt_of_lt_of_le (by positivity) hge

/-- Let `A` be an `m × n` matrix with independent columns, and let `b` have a nonzero projection
`p` on `C(A)`. If `b` changes to `b + δb`, the least squares solution changes from `x̂` to
`x̂ + δx̂` with `‖δx̂‖ / ‖x̂‖ ≤ κ(A) ‖δb‖ / ‖p‖`. -/
@[book "prop:lsq-sensitivity"]
theorem lsq_sensitivity (A : Mat m n) (hA : LinIndep ℝ A.col) (b δb : Vec m)
    (hp : colProj A b ≠ 0) (xh δx : Vec n) (h₁ : IsLeastSquares A b xh)
    (h₂ : IsLeastSquares A (b + δb) (xh + δx)) :
    length δx / length xh ≤ condNumber A * (length δb / length (colProj A b)) := by
  have hpx : A *ᵥ xh = colProj A b := ((isLeastSquares_iff_eq_colProj A b).1 xh).mp h₁
  have n₁ := (isLeastSquares_iff_normal A b xh).mp h₁
  have n₂ := (isLeastSquares_iff_normal A (b + δb) (xh + δx)).mp h₂
  have hT : Aᵀ *ᵥ (δb - A *ᵥ δx) = 0 := by
    rw [mulVec_add, n₁, mulVec_add] at n₂
    rw [mulVec_sub, mulVec_mulVec, sub_eq_zero]
    exact (add_left_cancel n₂).symm
  have hdb : length (A *ᵥ δx) ≤ length δb := by
    rw [length_le_length_iff]
    have hc : (δb - A *ᵥ δx) ⬝ᵥ (A *ᵥ δx) = 0 := by
      rw [dot_mulVec_eq, hT, zero_dotProduct]
    have e : δb = (δb - A *ᵥ δx) + A *ᵥ δx := by abel
    have h3 : δb ⬝ᵥ δb = (δb - A *ᵥ δx) ⬝ᵥ (δb - A *ᵥ δx) + (A *ᵥ δx) ⬝ᵥ (A *ᵥ δx) := by
      conv_lhs => rw [e]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, hc, dotProduct_comm (A *ᵥ δx), hc]
      ring
    rw [h3]
    linarith [dot_self_nonneg (δb - A *ᵥ δx)]
  have hx0 : xh ≠ 0 := by
    rintro rfl
    exact hp (by rw [← hpx, mulVec_zero])
  have hxpos := (length_pos_iff xh).mpr hx0
  have hppos := (length_pos_iff _).mpr hp
  have hmin := stretchMin_pos A hA hx0
  have ha : stretchMin A * length δx ≤ length δb :=
    (stretchMin_mul_le_length A δx).trans hdb
  have hb : length (colProj A b) ≤ stretchMax A * length xh := by
    rw [← hpx]
    exact length_mulVec_le_stretchMax A xh
  rw [div_le_iff₀ hxpos, condNumber]
  calc length δx ≤ length δb / stretchMin A := by
        rw [le_div_iff₀ hmin]
        linarith
    _ ≤ length δb / stretchMin A * (stretchMax A * length xh / length (colProj A b)) := by
        refine le_mul_of_one_le_right (div_nonneg (length_nonneg _) hmin.le) ?_
        rwa [one_le_div hppos]
    _ = stretchMax A / stretchMin A * (length δb / length (colProj A b)) * length xh := by
        ring

end LeastSquares

/-! ### Approximation of functions -/

section Fourier

/-- The `N` equally spaced sample times `t_k = 2πk/N` in one period. -/
noncomputable def sampleTime (N k : ℕ) : ℝ :=
  2 * π * k / N

/-- The sum of the points `exp (i q t_k)` of the unit circle is `0` when `0 < |q| < N`. -/
theorem sum_exp_sampleTime {N : ℕ} {q : ℤ} (hq : q ≠ 0) (hqN : |q| < N) :
    ∑ k ∈ range N, Complex.exp ((q * sampleTime N k : ℝ) * Complex.I) = 0 := by
  have hN0 : (N : ℤ) ≠ 0 := by
    have := abs_nonneg q
    omega
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
  set z := Complex.exp (q * (2 * π * Complex.I) / N) with hz
  have hk : ∀ k : ℕ, Complex.exp ((q * sampleTime N k : ℝ) * Complex.I) = z ^ k := by
    intro k
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    simp only [sampleTime]
    push_cast
    field_simp
  have hz1 : z ≠ 1 := by
    intro h
    rw [hz, Complex.exp_eq_one_iff] at h
    obtain ⟨j, hj⟩ := h
    rw [div_eq_iff hNc] at hj
    have hc : (q : ℂ) = j * N := by
      apply mul_right_cancel₀ Complex.two_pi_I_ne_zero
      rw [hj]
      ring
    have hqj : q = j * N := by exact_mod_cast hc
    rcases eq_or_ne j 0 with rfl | hj0
    · exact hq (by simpa using hqj)
    · have h1 := Int.one_le_abs hj0
      have h2 : |q| = |j| * N := by rw [hqj, abs_mul, Nat.abs_cast]
      nlinarith
  have hzN : z ^ N = 1 := by
    rw [hz, ← Complex.exp_nat_mul]
    convert Complex.exp_int_mul_two_pi_mul_I q using 2
    field_simp
  rw [Finset.sum_congr rfl fun k _ => hk k, geom_sum_eq hz1, hzN, sub_self, zero_div]

/-- The sums `Σ cos (q t_k)` and `Σ sin (q t_k)` for a whole number `q` with `|q| < N`: the sine
sum is `0`, and the cosine sum is `N` for `q = 0` and `0` otherwise. -/
theorem sum_cos_sin_sampleTime {N : ℕ} {q : ℤ} (hqN : |q| < N) :
    ∑ k ∈ range N, cos (q * sampleTime N k) = (if q = 0 then (N : ℝ) else 0) ∧
      ∑ k ∈ range N, sin (q * sampleTime N k) = 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have h := sum_exp_sampleTime hq hqN
    refine ⟨?_, ?_⟩
    · have := congrArg Complex.re h
      simp only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] at this
      simpa [hq] using this
    · have := congrArg Complex.im h
      simpa only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.zero_im] using this

/-- Let `m` be a whole number with `0 < m < N`. Then `Σ_{k=0}^{N-1} cos (m t_k) = 0` and
`Σ_{k=0}^{N-1} sin (m t_k) = 0`. -/
@[book "lem:lsq-sum-zero"]
theorem sum_cos_sin_eq_zero {N m : ℕ} (hm : 0 < m) (hmN : m < N) :
    ∑ k ∈ range N, cos (m * sampleTime N k) = 0 ∧ ∑ k ∈ range N, sin (m * sampleTime N k) = 0 := by
  have h := sum_cos_sin_sampleTime (N := N) (q := m) (by rw [Nat.abs_cast]; exact_mod_cast hmN)
  simpa [hm.ne'] using h

/-- The vector `c_j` of the samples of `cos j t` at the times `t_k`. -/
noncomputable def cosVec (N j : ℕ) : Vec N :=
  fun k => cos (j * sampleTime N k)

/-- The vector `s_j` of the samples of `sin j t` at the times `t_k`. -/
noncomputable def sinVec (N j : ℕ) : Vec N :=
  fun k => sin (j * sampleTime N k)

theorem cosVec_dot_cosVec (N j l : ℕ) : cosVec N j ⬝ᵥ cosVec N l =
    (∑ k ∈ range N, cos (((j : ℤ) - l : ℤ) * sampleTime N k) +
      ∑ k ∈ range N, cos (((j : ℤ) + l : ℤ) * sampleTime N k)) / 2 := by
  simp only [dotProduct, cosVec]
  rw [Fin.sum_univ_eq_sum_range (fun k => cos (j * sampleTime N k) * cos (l * sampleTime N k)),
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [sub_mul, add_mul, cos_sub, cos_add]
  ring

theorem sinVec_dot_sinVec (N j l : ℕ) : sinVec N j ⬝ᵥ sinVec N l =
    (∑ k ∈ range N, cos (((j : ℤ) - l : ℤ) * sampleTime N k) -
      ∑ k ∈ range N, cos (((j : ℤ) + l : ℤ) * sampleTime N k)) / 2 := by
  simp only [dotProduct, sinVec]
  rw [Fin.sum_univ_eq_sum_range (fun k => sin (j * sampleTime N k) * sin (l * sampleTime N k)),
    ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [sub_mul, add_mul, cos_sub, cos_add]
  ring

theorem sinVec_dot_cosVec (N j l : ℕ) : sinVec N j ⬝ᵥ cosVec N l =
    (∑ k ∈ range N, sin (((j : ℤ) + l : ℤ) * sampleTime N k) +
      ∑ k ∈ range N, sin (((j : ℤ) - l : ℤ) * sampleTime N k)) / 2 := by
  simp only [dotProduct, sinVec, cosVec]
  rw [Fin.sum_univ_eq_sum_range (fun k => sin (j * sampleTime N k) * cos (l * sampleTime N k)),
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [sub_mul, add_mul, sin_sub, sin_add]
  ring

/-- Let `N ≥ 3`, and let `j` and `l` be whole numbers with `0 ≤ j, l < N/2`. Then the vectors
`c₀, c₁, s₁, c₂, s₂, …` with index below `N/2` are orthogonal, and `c₀ · c₀ = N`,
`c_j · c_j = s_j · s_j = N/2` for `1 ≤ j < N/2`.

In Lean: `j < N/2` reads `2 j < N`. The orthogonality is `s_j · c_l = 0` for all such `j`, `l`,
and `c_j · c_l = s_j · s_l = 0` for `j ≠ l`. The proof does not need `N ≥ 3`, so it is left out. -/
@[book "prop:discrete-fourier"]
theorem discrete_fourier {N j l : ℕ} (hj : 2 * j < N) (hl : 2 * l < N) :
    sinVec N j ⬝ᵥ cosVec N l = 0 ∧
      (j ≠ l → cosVec N j ⬝ᵥ cosVec N l = 0 ∧ sinVec N j ⬝ᵥ sinVec N l = 0) ∧
      cosVec N 0 ⬝ᵥ cosVec N 0 = N ∧
      (1 ≤ j → cosVec N j ⬝ᵥ cosVec N j = N / 2 ∧ sinVec N j ⬝ᵥ sinVec N j = N / 2) := by
  have hsub : |((j : ℤ) - l : ℤ)| < N := abs_lt.mpr ⟨by omega, by omega⟩
  have hadd : |((j : ℤ) + l : ℤ)| < N := abs_lt.mpr ⟨by omega, by omega⟩
  have hjj : |((j : ℤ) + j : ℤ)| < N := abs_lt.mpr ⟨by omega, by omega⟩
  have h00 : |((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)| < N := abs_lt.mpr ⟨by omega, by omega⟩
  refine ⟨?_, fun hne => ⟨?_, ?_⟩, ?_, fun h1 => ⟨?_, ?_⟩⟩
  · rw [sinVec_dot_cosVec, (sum_cos_sin_sampleTime hadd).2, (sum_cos_sin_sampleTime hsub).2]
    norm_num
  · rw [cosVec_dot_cosVec, (sum_cos_sin_sampleTime hsub).1, (sum_cos_sin_sampleTime hadd).1,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    norm_num
  · rw [sinVec_dot_sinVec, (sum_cos_sin_sampleTime hsub).1, (sum_cos_sin_sampleTime hadd).1,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    norm_num
  · rw [cosVec_dot_cosVec, sub_self, (sum_cos_sin_sampleTime h00).1]
    simp
  · rw [cosVec_dot_cosVec, sub_self, (sum_cos_sin_sampleTime hjj).1, ite_eq_right (by omega)]
    simp
  · rw [sinVec_dot_sinVec, sub_self, (sum_cos_sin_sampleTime hjj).1, ite_eq_right (by omega)]
    simp

/-- Let `f` be the vector of the samples of `f` at the `N` times `t_k`. Its discrete Fourier
coefficients are `a₀ = (1/N) f · c₀`, `a_j = (2/N) f · c_j` and `b_j = (2/N) f · s_j` for
`1 ≤ j < N/2`. This is the coefficient `a_j`. -/
@[book "def:fourier-coefficient"]
noncomputable def fourierA (N : ℕ) (f : Vec N) (j : ℕ) : ℝ :=
  if j = 0 then 1 / N * (f ⬝ᵥ cosVec N 0) else 2 / N * (f ⬝ᵥ cosVec N j)

/-- The discrete Fourier coefficient `b_j = (2/N) f · s_j` of the vector `f` of samples. -/
@[book "def:fourier-coefficient"]
noncomputable def fourierB (N : ℕ) (f : Vec N) (j : ℕ) : ℝ :=
  2 / N * (f ⬝ᵥ sinVec N j)

/-- The vector of the samples of a function `f` at the `N` times `t_k`. -/
noncomputable def samples (N : ℕ) (f : ℝ → ℝ) : Vec N :=
  fun k => f (sampleTime N k)

/-- The trigonometric polynomial `p(t) = a₀ + Σ_{j=1}^{n} (a_j cos jt + b_j sin jt)` of degree at
most `n`. -/
noncomputable def trigPoly (n : ℕ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  a 0 + ∑ j ∈ Icc 1 n, (a j * cos (j * t) + b j * sin (j * t))

/-- The dot product with the samples of a trigonometric polynomial, through the coefficients. -/
theorem dot_samples_trigPoly {N : ℕ} (n : ℕ) (a b : ℕ → ℝ) (v : Vec N) :
    v ⬝ᵥ samples N (trigPoly n a b) = a 0 * (v ⬝ᵥ cosVec N 0) +
      ∑ j ∈ Icc 1 n, (a j * (v ⬝ᵥ cosVec N j) + b j * (v ⬝ᵥ sinVec N j)) := by
  have e : samples N (trigPoly n a b) =
      a 0 • cosVec N 0 + ∑ j ∈ Icc 1 n, (a j • cosVec N j + b j • sinVec N j) := by
    ext k
    simp [samples, trigPoly, cosVec, sinVec, Finset.sum_apply]
  rw [e, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- Let `1 ≤ n < N/2`. Among all trigonometric polynomials `p` of degree at most `n`, the sum of
squares `Σ_k (f(t_k) - p(t_k))²` is least for `p(t) = a₀ + Σ_{j=1}^{n} (a_j cos jt + b_j sin jt)`,
with the Fourier coefficients of `f`, and the least sum is
`‖f‖² - N a₀² - (N/2) Σ_{j=1}^{n} (a_j² + b_j²)`.

In Lean: `n < N/2` reads `2 n < N`, and `‖f‖²` is `f · f` for the vector `f` of the samples. The
proof does not need `1 ≤ n`, so it is left out. -/
@[book "thm:lsq-best-trigonometric"]
theorem best_trigonometric {N n : ℕ} (hnN : 2 * n < N) (f : ℝ → ℝ) :
    (∀ α β : ℕ → ℝ,
      ∑ k : Fin N, (f (sampleTime N k) -
          trigPoly n (fourierA N (samples N f)) (fourierB N (samples N f)) (sampleTime N k)) ^ 2 ≤
        ∑ k : Fin N, (f (sampleTime N k) - trigPoly n α β (sampleTime N k)) ^ 2) ∧
      ∑ k : Fin N, (f (sampleTime N k) -
          trigPoly n (fourierA N (samples N f)) (fourierB N (samples N f)) (sampleTime N k)) ^ 2 =
        samples N f ⬝ᵥ samples N f - N * fourierA N (samples N f) 0 ^ 2 -
          N / 2 * ∑ j ∈ Icc 1 n, (fourierA N (samples N f) j ^ 2 + fourierB N (samples N f) j ^ 2)
      := by
  set fv := samples N f with hfv
  set a := fourierA N fv with ha
  set b := fourierB N fv with hb
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  have hsq : ∀ α β : ℕ → ℝ, ∑ k : Fin N, (f (sampleTime N k) - trigPoly n α β (sampleTime N k)) ^ 2
      = (fv - samples N (trigPoly n α β)) ⬝ᵥ (fv - samples N (trigPoly n α β)) := by
    intro α β
    simp [dotProduct, hfv, samples, sq]
  have hj : ∀ j ∈ Icc 1 n, 2 * j < N := fun j hj => by
    have := (Finset.mem_Icc.mp hj).2
    omega
  have hj1 : ∀ j ∈ Icc 1 n, j ≠ 0 := fun j hj => by
    have := (Finset.mem_Icc.mp hj).1
    omega
  have h0 : 2 * 0 < N := by omega
  -- The coefficients from the dot products.
  have hf0 : fv ⬝ᵥ cosVec N 0 = N * a 0 := by
    rw [ha, fourierA, ite_eq_left rfl]
    field_simp
  have hfc : ∀ j ∈ Icc 1 n, fv ⬝ᵥ cosVec N j = N / 2 * a j := fun j hjm => by
    rw [ha, fourierA, ite_eq_right (hj1 j hjm)]
    field_simp
  have hfs : ∀ j ∈ Icc 1 n, fv ⬝ᵥ sinVec N j = N / 2 * b j := fun j hjm => by
    rw [hb, fourierB]
    field_simp
  set g := samples N (trigPoly n a b) with hg
  set r := fv - g with hr
  -- The residual is orthogonal to `c₀`, `c_l` and `s_l`.
  have hr0 : r ⬝ᵥ cosVec N 0 = 0 := by
    have hg0 : cosVec N 0 ⬝ᵥ g = N * a 0 := by
      rw [hg, dot_samples_trigPoly, (discrete_fourier h0 h0).2.2.1]
      rw [Finset.sum_eq_zero, add_zero, mul_comm]
      intro j hjm
      rw [dotProduct_comm, (discrete_fourier (hj j hjm) h0).2.1 (hj1 j hjm) |>.1,
        dotProduct_comm, (discrete_fourier (hj j hjm) h0).1]
      ring
    rw [hr, sub_dotProduct, hf0, dotProduct_comm, hg0, sub_self]
  have hrc : ∀ l ∈ Icc 1 n, r ⬝ᵥ cosVec N l = 0 := by
    intro l hl
    have hgl : cosVec N l ⬝ᵥ g = N / 2 * a l := by
      rw [hg, dot_samples_trigPoly, (discrete_fourier (hj l hl) h0).2.1 (hj1 l hl) |>.1,
        mul_zero, zero_add, Finset.sum_eq_single l]
      · rw [(discrete_fourier (hj l hl) (hj l hl)).2.2.2 (Finset.mem_Icc.mp hl).1 |>.1,
          dotProduct_comm, (discrete_fourier (hj l hl) (hj l hl)).1]
        ring
      · intro j hjm hjl
        rw [(discrete_fourier (hj l hl) (hj j hjm)).2.1 (Ne.symm hjl) |>.1, dotProduct_comm,
          (discrete_fourier (hj j hjm) (hj l hl)).1]
        ring
      · intro h
        exact absurd hl h
    rw [hr, sub_dotProduct, hfc l hl, dotProduct_comm, hgl, sub_self]
  have hrs : ∀ l ∈ Icc 1 n, r ⬝ᵥ sinVec N l = 0 := by
    intro l hl
    have hgl : sinVec N l ⬝ᵥ g = N / 2 * b l := by
      rw [hg, dot_samples_trigPoly, (discrete_fourier (hj l hl) h0).1, mul_zero, zero_add,
        Finset.sum_eq_single l]
      · rw [(discrete_fourier (hj l hl) (hj l hl)).2.2.2 (Finset.mem_Icc.mp hl).1 |>.2,
          (discrete_fourier (hj l hl) (hj l hl)).1]
        ring
      · intro j hjm hjl
        rw [(discrete_fourier (hj l hl) (hj j hjm)).2.1 (Ne.symm hjl) |>.2,
          (discrete_fourier (hj l hl) (hj j hjm)).1]
        ring
      · intro h
        exact absurd hl h
    rw [hr, sub_dotProduct, hfs l hl, dotProduct_comm, hgl, sub_self]
  have hrp : ∀ α β : ℕ → ℝ, r ⬝ᵥ samples N (trigPoly n α β) = 0 := by
    intro α β
    rw [dot_samples_trigPoly, hr0, mul_zero, zero_add]
    exact Finset.sum_eq_zero fun j hjm => by simp [hrc j hjm, hrs j hjm]
  have hrr : r ⬝ᵥ r = fv ⬝ᵥ fv - fv ⬝ᵥ g := by
    have : r ⬝ᵥ r = r ⬝ᵥ fv - r ⬝ᵥ g := by rw [hr, dotProduct_sub]
    rw [this, hg, hrp, sub_zero, hr, sub_dotProduct, dotProduct_comm g]
  refine ⟨fun α β => ?_, ?_⟩
  · rw [hsq, hsq, ← hg, ← hr]
    set h := samples N (trigPoly n α β)
    have e : fv - h = r + (g - h) := by rw [hr]; abel
    have hc : r ⬝ᵥ (g - h) = 0 := by rw [dotProduct_sub, hg, hrp, hrp, sub_self]
    rw [e, add_dotProduct, dotProduct_add, dotProduct_add, hc, dotProduct_comm (g - h) r, hc]
    nlinarith [dot_self_nonneg (g - h)]
  · have hs : ∑ j ∈ Icc 1 n, (a j * (fv ⬝ᵥ cosVec N j) + b j * (fv ⬝ᵥ sinVec N j)) =
        N / 2 * ∑ j ∈ Icc 1 n, (a j ^ 2 + b j ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hjm => by rw [hfc j hjm, hfs j hjm]; ring
    rw [hsq, ← hg, ← hr, hrr, hg, dot_samples_trigPoly, hf0, hs]
    ring

end Fourier

end Math3.A1
