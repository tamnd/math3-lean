/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.UnitaryGroup
import Math3.A2.Ch08Complex

/-!
# A2 Chapter 9: the spectral theorems

This module states and proves the results of Chapter 9 of the volume A2.

* Schur forms of a complex matrix.
* Normal operators and normal matrices, the norm test for a normal operator, and the kernel, the
  eigenvectors and the orthogonality of the eigenvectors of a normal operator.
* Positive and positive definite operators, with their link to Mathlib's
  `LinearMap.IsPositive`, and square roots.
* Positive operators have eigenvalues at least `0`, `R^* R` is positive, and a positive square
  root `R` of `T` gives `T = R^* R`.
* Polar decompositions.

Schur's theorem, the triangular normal matrices, the complex spectral theorem, the real normal
form, commuting normal operators, the existence and the uniqueness of the positive square root,
the existence of the polar decomposition and the singular value decomposition are not stated
here.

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
