/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Math3.Core

/-!
# A2 Chapter 8: complex inner products

This module states and proves the results of Chapter 8 of the volume A2.

* Hermitian inner products, with their link to Mathlib's `InnerProductSpace ℂ`, and the
  conjugate transpose of a complex matrix.
* The Cauchy-Schwarz inequality with its case of equality, the polarization identity and
  Bessel's inequality.
* The Riesz representation of a linear functional, and the existence and the uniqueness of the
  adjoint.
* Unitary operators and matrices, and three tests for a unitary operator.
* Self-adjoint operators and Hermitian matrices: the values `⟨v, Tv⟩` and the eigenvalues are
  real, and eigenvectors for different eigenvalues are orthogonal.
* The discrete Fourier transform.

The case of equality in Bessel's inequality, the formula for the Riesz vector in an orthonormal
basis, the tests for a unitary operator by orthonormal bases and by the columns of a matrix, and
the unitarity of the Fourier matrix are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A2

open scoped InnerProductSpace ComplexConjugate Matrix

/-! ### Hermitian inner products -/

/-- Let `V` be a vector space over `ℂ`. A Hermitian inner product on `V` assigns to each pair of
vectors `u`, `v` of `V` a complex number `⟨u, v⟩` such that for all `u`, `v`, `w` in `V` and each
complex number `c`:

1. `⟨u, v + w⟩ = ⟨u, v⟩ + ⟨u, w⟩` and `⟨u, cv⟩ = c⟨u, v⟩` (linearity in the second slot);
2. `⟨v, u⟩ = conj ⟨u, v⟩` (conjugate symmetry);
3. `⟨v, v⟩ ≥ 0`, and `⟨v, v⟩ = 0` only for `v = 0` (positivity).

In Lean: `⟨v, v⟩ ≥ 0` says that `⟨v, v⟩` is real and not negative. By `cipHermitianOfInner`, the
inner product of Mathlib's `InnerProductSpace ℂ V` is a Hermitian inner product. -/
@[book "def:cip-hermitian-inner-product"]
structure CipHermitian (E : Type*) [AddCommGroup E] [Module ℂ E] where
  /-- The inner product `⟨u, v⟩`. -/
  inner : E → E → ℂ
  /-- Additivity in the second slot. -/
  add_right : ∀ u v w : E, inner u (v + w) = inner u v + inner u w
  /-- Homogeneity in the second slot. -/
  smul_right : ∀ (c : ℂ) (u v : E), inner u (c • v) = c * inner u v
  /-- Conjugate symmetry. -/
  conj_symm : ∀ u v : E, inner v u = conj (inner u v)
  /-- `⟨v, v⟩` is real and not negative. -/
  nonneg : ∀ v : E, (inner v v).im = 0 ∧ 0 ≤ (inner v v).re
  /-- `⟨v, v⟩ = 0` only for `v = 0`. -/
  definite : ∀ v : E, inner v v = 0 → v = 0

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The inner product of Mathlib's `InnerProductSpace ℂ V` is a Hermitian inner product. -/
def cipHermitianOfInner : CipHermitian V where
  inner u v := ⟪u, v⟫_ℂ
  add_right u v w := inner_add_right u v w
  smul_right c u v := inner_smul_right u v c
  conj_symm u v := (inner_conj_symm v u).symm
  nonneg v := ⟨by simpa using inner_self_im (𝕜 := ℂ) v,
    by simpa using inner_self_nonneg (𝕜 := ℂ) (x := v)⟩
  definite _ h := inner_self_eq_zero.mp h

/-- The conjugate transpose of an `m × n` complex matrix `A` is the `n × m` matrix `A^*` with the
entries `(A^*)_{jk} = conj a_{kj}`.

In Lean: this is Mathlib's `Aᴴ`. By `cipConjTranspose_apply`, its entry `(j, k)` is
`conj (A k j)`. -/
@[book "def:cip-conjugate-transpose"]
abbrev cipConjTranspose {m n : Type*} (A : Matrix m n ℂ) : Matrix n m ℂ :=
  Aᴴ

/-- The entry `(j, k)` of `A^*` is `conj (A k j)`. -/
theorem cipConjTranspose_apply {m n : Type*} (A : Matrix m n ℂ) (j : n) (k : m) :
    cipConjTranspose A j k = conj (A k j) :=
  rfl

/-! ### Orthonormal lists -/

/-- For all vectors `u` and `v` of a complex inner product space, `|⟨u, v⟩| ≤ ‖u‖ ‖v‖`. Equality
holds if and only if one of `u` and `v` is a multiple of the other. -/
@[book "thm:cip-cauchy-schwarz"]
theorem cip_cauchy_schwarz (u v : V) :
    ‖⟪u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ ∧
      (‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ ↔ ∃ c : ℂ, v = c • u ∨ u = c • v) := by
  refine ⟨norm_inner_le_norm u v, ?_⟩
  by_cases hu : u = 0
  · subst hu
    simp only [inner_zero_left, norm_zero, zero_mul, true_iff]
    exact ⟨0, Or.inr (zero_smul ℂ v).symm⟩
  by_cases hv : v = 0
  · subst hv
    simp only [inner_zero_right, norm_zero, mul_zero, true_iff]
    exact ⟨0, Or.inl (zero_smul ℂ u).symm⟩
  rw [norm_inner_eq_norm_iff hu hv]
  constructor
  · rintro ⟨r, -, h⟩
    exact ⟨r, Or.inl h⟩
  · rintro ⟨c, h | h⟩
    · refine ⟨c, ?_, h⟩
      rintro rfl
      exact hv (by simpa using h)
    · have hc : c ≠ 0 := by
        rintro rfl
        exact hu (by simpa using h)
      refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
      rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- For all vectors `u` and `v` of a complex inner product space,
`⟨u, v⟩ = (1/4) (‖u + v‖² - ‖v - u‖² + i ‖iu + v‖² - i ‖v - iu‖²)`. -/
@[book "prop:cip-polarization"]
theorem cip_polarization (u v : V) :
    ⟪u, v⟫_ℂ = ((‖u + v‖ : ℂ) ^ 2 - (‖v - u‖ : ℂ) ^ 2
      + Complex.I * (‖Complex.I • u + v‖ : ℂ) ^ 2
      - Complex.I * (‖v - Complex.I • u‖ : ℂ) ^ 2) / 4 := by
  have h1 : ‖v - u‖ = ‖u - v‖ := norm_sub_rev v u
  have h2 : ‖Complex.I • u + v‖ = ‖u - Complex.I • v‖ := by
    have : Complex.I • u + v = Complex.I • (u - Complex.I • v) := by
      rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
    rw [this, norm_smul, Complex.norm_I, one_mul]
  have h3 : ‖v - Complex.I • u‖ = ‖u + Complex.I • v‖ := by
    have : v - Complex.I • u = (-Complex.I) • (u + Complex.I • v) := by
      rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul]
      abel
    rw [this, norm_smul, norm_neg, Complex.norm_I, one_mul]
  rw [h1, h2, h3, inner_eq_sum_norm_sq_div_four (𝕜 := ℂ)]
  simp only [RCLike.I_to_complex, Complex.coe_algebraMap]
  ring

/-- Let `e_1, ..., e_m` be an orthonormal list in a complex inner product space `V`. For each `v`
in `V`, `∑ |⟨e_k, v⟩|² ≤ ‖v‖²`.

In Lean: the list is a family `e` with Mathlib's `Orthonormal ℂ e`, and the sum runs over a finite
set `s` of indices.

Partial: The case of equality is left out. -/
@[book "prop:cip-bessel"]
theorem cip_bessel {ι : Type*} {e : ι → V} (he : Orthonormal ℂ e) (s : Finset ι) (v : V) :
    ∑ k ∈ s, ‖⟪e k, v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2 :=
  Orthonormal.sum_inner_products_le v he

/-! ### The Riesz representation and the adjoint -/

/-- Let `V` be a finite-dimensional complex inner product space and let `φ` be a linear
functional on `V`. There is exactly one vector `u` in `V` such that `φ(v) = ⟨u, v⟩` for every
`v` in `V`.

In Lean: the statement is the existence and uniqueness of `u`.

Partial: The formula for `u` in an orthonormal basis is left out. -/
@[book "thm:cip-riesz"]
theorem cip_riesz [FiniteDimensional ℂ V] (φ : V →ₗ[ℂ] ℂ) :
    ∃! u : V, ∀ v : V, φ v = ⟪u, v⟫_ℂ := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  refine ⟨(InnerProductSpace.toDual ℂ V).symm (LinearMap.toContinuousLinearMap φ),
    fun v => ?_, fun u hu => ?_⟩
  · rw [InnerProductSpace.toDual_symm_apply]
    rfl
  · apply ext_inner_right (𝕜 := ℂ)
    intro v
    rw [← hu v, InnerProductSpace.toDual_symm_apply]
    rfl

/-- Let `V` and `W` be finite-dimensional complex inner product spaces and let `T : V → W` be
linear. There is exactly one map `T^* : W → V` such that `⟨T^* w, v⟩ = ⟨w, Tv⟩` for all `v` in
`V` and `w` in `W`. The map `T^*` is linear.

In Lean: Mathlib's `LinearMap.adjoint T` is linear and has the property, and each map with the
property is equal to it. -/
@[book "thm:cip-adjoint-exists"]
theorem cip_adjoint_exists [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (T : V →ₗ[ℂ] W) :
    (∀ (w : W) (v : V), ⟪LinearMap.adjoint T w, v⟫_ℂ = ⟪w, T v⟫_ℂ) ∧
    ∀ S : W → V, (∀ (w : W) (v : V), ⟪S w, v⟫_ℂ = ⟪w, T v⟫_ℂ) → S = LinearMap.adjoint T := by
  refine ⟨fun w v => LinearMap.adjoint_inner_left T v w, fun S hS => ?_⟩
  funext w
  apply ext_inner_right (𝕜 := ℂ)
  intro v
  rw [hS, LinearMap.adjoint_inner_left]

/-- The map `T^*` of the theorem on the existence of the adjoint is the adjoint of `T`.

In Lean: this is Mathlib's `LinearMap.adjoint T`. -/
@[book "def:cip-adjoint"]
noncomputable abbrev cipAdjoint [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (T : V →ₗ[ℂ] W) : W →ₗ[ℂ] V :=
  LinearMap.adjoint T

/-! ### Unitary operators -/

/-- Let `V` be a finite-dimensional complex inner product space. An operator `U` on `V` is a
unitary operator when `⟨Uu, Uv⟩ = ⟨u, v⟩` for all `u` and `v` in `V`. -/
@[book "def:cip-unitary"]
def CipUnitary (U : V →ₗ[ℂ] V) : Prop :=
  ∀ u v : V, ⟪U u, U v⟫_ℂ = ⟪u, v⟫_ℂ

/-- A square complex matrix `U` is a unitary matrix when `U^* U = I`.

In Lean: by `cipUnitaryMatrix_iff`, these are the matrices of Mathlib's `Matrix.unitaryGroup`. -/
@[book "def:cip-unitary"]
def CipUnitaryMatrix {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) : Prop :=
  Uᴴ * U = 1

/-- The unitary matrices are the matrices of Mathlib's `Matrix.unitaryGroup`. -/
theorem cipUnitaryMatrix_iff {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) :
    CipUnitaryMatrix U ↔ U ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  rfl

/-- Let `U` be an operator on a complex inner product space `V` of finite dimension `n`. The
following are equivalent:

1. `U` is unitary: `⟨Uu, Uv⟩ = ⟨u, v⟩` for all `u` and `v`;
2. `‖Uv‖ = ‖v‖` for every `v`;
3. `U^* U = I`;
4. `U` is invertible and `U⁻¹ = U^*`.

In Lean: part 4 says `U U^* = I` and `U^* U = I`.

Partial: Parts 5 and 6, on orthonormal bases and on the columns of a matrix, are left out. -/
@[book "thm:cip-unitary-equivalent"]
theorem cip_unitary_equivalent [FiniteDimensional ℂ V] (U : V →ₗ[ℂ] V) :
    (CipUnitary U ↔ ∀ v : V, ‖U v‖ = ‖v‖) ∧
    (CipUnitary U ↔ LinearMap.adjoint U * U = 1) ∧
    (CipUnitary U ↔ U * LinearMap.adjoint U = 1 ∧ LinearMap.adjoint U * U = 1) := by
  have h13 : CipUnitary U ↔ LinearMap.adjoint U * U = 1 := by
    constructor
    · intro h
      apply LinearMap.ext
      intro u
      apply ext_inner_right (𝕜 := ℂ)
      intro v
      calc ⟪(LinearMap.adjoint U * U) u, v⟫_ℂ = ⟪U u, U v⟫_ℂ :=
            LinearMap.adjoint_inner_left U v (U u)
        _ = ⟪u, v⟫_ℂ := h u v
        _ = ⟪(1 : V →ₗ[ℂ] V) u, v⟫_ℂ := rfl
    · intro h u v
      calc ⟪U u, U v⟫_ℂ = ⟪(LinearMap.adjoint U * U) u, v⟫_ℂ :=
            (LinearMap.adjoint_inner_left U v (U u)).symm
        _ = ⟪u, v⟫_ℂ := by rw [h]; rfl
  refine ⟨(LinearMap.norm_map_iff_inner_map_map U).symm, h13, ?_⟩
  rw [h13]
  exact ⟨fun h => ⟨mul_eq_one_comm.mp h, h⟩, And.right⟩

/-! ### Self-adjoint operators -/

/-- An operator `T` on a finite-dimensional complex inner product space is self-adjoint when
`T^* = T`, that is, when `⟨Tu, v⟩ = ⟨u, Tv⟩` for all `u` and `v`.

In Lean: by `cipSelfAdjoint_iff`, this is Mathlib's `LinearMap.IsSymmetric`. -/
@[book "def:cip-self-adjoint"]
def CipSelfAdjoint (T : V →ₗ[ℂ] V) : Prop :=
  ∀ u v : V, ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ

/-- A square complex matrix `A` with `A^* = A` is a Hermitian matrix.

In Lean: this is Mathlib's `Matrix.IsHermitian`, by `cipHermitianMatrix_iff`. -/
@[book "def:cip-self-adjoint"]
def CipHermitianMatrix {n : Type*} (A : Matrix n n ℂ) : Prop :=
  Aᴴ = A

/-- A self-adjoint operator is a symmetric operator in the sense of Mathlib. -/
theorem cipSelfAdjoint_iff (T : V →ₗ[ℂ] V) : CipSelfAdjoint T ↔ T.IsSymmetric :=
  Iff.rfl

/-- A Hermitian matrix is a Hermitian matrix in the sense of Mathlib. -/
theorem cipHermitianMatrix_iff {n : Type*} (A : Matrix n n ℂ) :
    CipHermitianMatrix A ↔ A.IsHermitian :=
  Iff.rfl

/-- Let `T` be an operator on a finite-dimensional complex inner product space `V`.

1. If `T` is self-adjoint, then `⟨v, Tv⟩` is real for every `v`, every eigenvalue of `T` is
   real, and eigenvectors of `T` for different eigenvalues are orthogonal.
2. If `⟨v, Tv⟩` is real for every `v`, then `T` is self-adjoint.

In Lean: a complex number is real when its imaginary part is `0`. The eigenvectors are any
vectors `u` and `v` with `Tu = au` and `Tv = bv`, for `a ≠ b`. -/
@[book "thm:cip-self-adjoint-real"]
theorem cip_self_adjoint_real (T : V →ₗ[ℂ] V) :
    (CipSelfAdjoint T →
      (∀ v : V, (⟪v, T v⟫_ℂ).im = 0) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue T μ → μ.im = 0) ∧
      ∀ (a b : ℂ) (u v : V), a ≠ b → T u = a • u → T v = b • v → ⟪u, v⟫_ℂ = 0) ∧
    ((∀ v : V, (⟪v, T v⟫_ℂ).im = 0) → CipSelfAdjoint T) := by
  refine ⟨fun hT => ⟨fun v => ?_, fun μ hμ => ?_, fun a b u v hab hu hv => ?_⟩, fun h => ?_⟩
  · have hT' : T.IsSymmetric := hT
    have h := (LinearMap.isSymmetric_iff_inner_map_self_real T).mp hT' v
    rw [← hT' v v]
    exact Complex.conj_eq_iff_im.mp h
  · have hT' : T.IsSymmetric := hT
    exact Complex.conj_eq_iff_im.mp (hT'.conj_eigenvalue_eq_self hμ)
  · have hT' : T.IsSymmetric := hT
    exact hT'.orthogonalFamily_eigenspaces hab ⟨u, Module.End.mem_eigenspace_iff.mpr hu⟩
      ⟨v, Module.End.mem_eigenspace_iff.mpr hv⟩
  · refine (LinearMap.isSymmetric_iff_inner_map_self_real T).mpr fun v => ?_
    rw [Complex.conj_eq_iff_im, ← inner_conj_symm, Complex.conj_im, h v, neg_zero]

/-! ### The discrete Fourier transform -/

/-- The discrete Fourier transform of `x` in `ℂ^N` is the vector `X = U^* x` of its coordinates
in the Fourier basis: `X_k = (1/√N) ∑_j e^{-2πijk/N} x_j` for `k = 0, ..., N - 1`. -/
@[book "def:cip-dft"]
noncomputable def cipDFT {N : ℕ} (x : Fin N → ℂ) : Fin N → ℂ :=
  fun k => ((Real.sqrt N : ℝ) : ℂ)⁻¹ *
    ∑ j : Fin N, Complex.exp (-2 * Real.pi * Complex.I * (j : ℕ) * (k : ℕ) / N) * x j

end Math3.A2
