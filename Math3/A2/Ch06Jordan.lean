/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Math3.Core

/-!
# A2 Chapter 6: the Jordan form

This module states and proves the results of Chapter 6 of the volume A2.

* Generalized eigenvectors and generalized eigenspaces.
* The chain of the kernels of the powers of an operator, and where it stops.
* A generalized eigenspace is invariant, `T - λ` is nilpotent on it and `T - μ` is invertible on
  it for `μ ≠ λ`, and it is not zero exactly for an eigenvalue `λ`.
* Jordan chains, Jordan blocks, Jordan matrices and Jordan forms, and real Jordan blocks.

The decomposition into generalized eigenspaces, the independence of a chain, the existence of
chain bases and dot diagrams, the existence and the uniqueness of the Jordan form, the
similarity test, the nilpotent classes, the perturbed block, the powers and the exponential of a
block, the stability test, the determinant of an exponential and the real Jordan form theorem
are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A2

open Module Module.End

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-! ### Generalized eigenvectors -/

/-- Let `λ` be in `F`. A generalized eigenvector of `T` for `λ` is a vector `v ≠ 0` with
`(T - λ)^k v = 0` for some `k ≥ 1`.

In Lean: `T - λ` is `T - λ • 1`. By `jorGenEigenvector_iff`, a generalized eigenvector is a
nonzero vector of Mathlib's `maxGenEigenspace T λ`. -/
@[book "def:jor-generalized-eigenvector"]
def JorGenEigenvector (T : Module.End F V) (μ : F) (v : V) : Prop :=
  v ≠ 0 ∧ ∃ k : ℕ, 1 ≤ k ∧ ((T - μ • 1) ^ k) v = 0

/-- The generalized eigenspace of `T` for `λ` is
`G_λ(T) = {v ∈ V : (T - λ)^k v = 0 for some k ≥ 1}`.

In Lean: this is Mathlib's `maxGenEigenspace T λ`. By `mem_jorGenEigenspace`, its vectors are
the `v` with `(T - λ)^k v = 0` for some `k ≥ 1`. -/
@[book "def:jor-generalized-eigenspace"]
abbrev jorGenEigenspace (T : Module.End F V) (μ : F) : Submodule F V :=
  T.maxGenEigenspace μ

/-- The vectors of `G_λ(T)` are the `v` with `(T - λ)^k v = 0` for some `k ≥ 1`. -/
theorem mem_jorGenEigenspace (T : Module.End F V) (μ : F) (v : V) :
    v ∈ jorGenEigenspace T μ ↔ ∃ k : ℕ, 1 ≤ k ∧ ((T - μ • 1) ^ k) v = 0 := by
  rw [mem_maxGenEigenspace]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, Nat.le_add_left 1 k, ?_⟩
    rw [pow_succ']
    change (T - μ • 1) (((T - μ • 1) ^ k) v) = 0
    rw [hk, map_zero]
  · rintro ⟨k, -, hk⟩
    exact ⟨k, hk⟩

/-- A generalized eigenvector is a nonzero vector of the generalized eigenspace. -/
theorem jorGenEigenvector_iff (T : Module.End F V) (μ : F) (v : V) :
    JorGenEigenvector T μ v ↔ v ≠ 0 ∧ v ∈ jorGenEigenspace T μ := by
  rw [mem_jorGenEigenspace]
  rfl

/-- Let `S` be an operator on `V`, with `dim V = n`. Then
`{0} = ker S^0 ⊆ ker S^1 ⊆ ker S^2 ⊆ ...`. If `ker S^k = ker S^(k+1)` for some `k`, then
`ker S^(k+j) = ker S^k` for each `j ≥ 0`. The chain stops at some `k ≤ n`, so
`ker S^n = ker S^(n+1) = ...`. -/
@[book "lem:jor-kernel-chain"]
theorem jor_kernel_chain [FiniteDimensional F V] (S : Module.End F V) :
    LinearMap.ker (S ^ 0) = ⊥ ∧
      (∀ k, LinearMap.ker (S ^ k) ≤ LinearMap.ker (S ^ (k + 1))) ∧
      (∀ k, LinearMap.ker (S ^ k) = LinearMap.ker (S ^ (k + 1)) →
        ∀ j, LinearMap.ker (S ^ (k + j)) = LinearMap.ker (S ^ k)) ∧
      ∀ m, finrank F V ≤ m → LinearMap.ker (S ^ m) = LinearMap.ker (S ^ finrank F V) := by
  refine ⟨?_, fun k => ?_, fun k h j => (ker_pow_constant h j).symm,
    fun m hm => ker_pow_eq_ker_pow_finrank_of_le hm⟩
  · rw [pow_zero, Module.End.one_eq_id, LinearMap.ker_id]
  · rw [pow_succ']
    exact LinearMap.ker_le_ker_comp (S ^ k) S

/-- Let `λ` be in `F`, and let `G = G_λ(T)`.

1. `G` is invariant under `T`.
2. On `G`, the operator `T - λ` is nilpotent.
3. For `μ ≠ λ`, the restriction of `T - μ` to `G` is invertible.
4. `G ≠ {0}` exactly when `λ` is an eigenvalue of `T`.

In Lean: `T - μ` is `T - algebraMap F _ μ`, and the restriction to `G` is
`LinearMap.restrict`. -/
@[book "prop:jor-generalized-invariant"]
theorem jor_generalized_invariant [FiniteDimensional F V] (T : Module.End F V) (μ : F) :
    (∀ v ∈ jorGenEigenspace T μ, T v ∈ jorGenEigenspace T μ) ∧
      IsNilpotent ((T - algebraMap F (Module.End F V) μ).restrict
        (mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes T μ) μ)) ∧
      (∀ ν : F, ν ≠ μ → Function.Bijective ((T - algebraMap F (Module.End F V) ν).restrict
        (mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes T ν) μ))) ∧
      (jorGenEigenspace T μ ≠ ⊥ ↔ T.HasEigenvalue μ) := by
  refine ⟨fun v hv => mapsTo_maxGenEigenspace_of_comm (Commute.refl T) μ hv,
    isNilpotent_restrict_maxGenEigenspace_sub_algebraMap T μ, fun ν hν => ?_,
    hasUnifEigenvalue_iff_hasUnifEigenvalue_one ENat.top_pos⟩
  have hinj : Function.Injective ((T - algebraMap F (Module.End F V) ν).restrict
      (mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes T ν) μ)) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨v, hv⟩ hker
    rw [LinearMap.mem_ker] at hker
    have h1 : (T - algebraMap F (Module.End F V) ν) v = 0 := congrArg Subtype.val hker
    have h2 : v ∈ T.eigenspace ν := by
      rw [mem_eigenspace_iff]
      rw [LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at h1
      exact h1
    have h3 : v ∈ T.maxGenEigenspace ν ⊓ T.maxGenEigenspace μ :=
      ⟨eigenspace_le_maxGenEigenspace h2, hv⟩
    rw [(disjoint_genEigenspace T hν ⊤ ⊤).eq_bot, Submodule.mem_bot] at h3
    rw [Submodule.mem_bot]
    exact Subtype.ext h3
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-! ### Jordan chains and Jordan blocks -/

/-- Let `u ≠ 0`, and let `k ≥ 1` be least with `N^k u = 0`. The list
`N^(k-1) u, N^(k-2) u, ..., N u, u` is the Jordan chain of `N` generated by `u`, or the chain
of `u` for short. Its length is `k`. The first vector `N^(k-1) u` is an eigenvector of `N` for
the eigenvalue `0`. A chain basis of `V` for `N` is a basis that is a union of disjoint chains.

In Lean: `jorChain N u k` is the list of the chain as a map on `Fin k`, with `i ↦ N^(k-1-i) u`.
Chain bases are not defined here. -/
@[book "def:jor-chain"]
def jorChain (N : Module.End F V) (u : V) (k : ℕ) : Fin k → V :=
  fun i => (N ^ (k - 1 - i)) u

/-- Let `λ` be in `F` and `k ≥ 1`. The Jordan block `J_k(λ)` is the `k × k` matrix with `λ` in
each diagonal entry, `1` in each entry `(i, i+1)`, and `0` elsewhere: `J_k(λ) = λ I_k + N_k`.
Here `N_k = J_k(0)` is the nilpotent shift, with `N_k e_1 = 0` and `N_k e_j = e_(j-1)`.

In Lean: the rows and columns are numbered from `0` to `k - 1`. -/
@[book "def:jor-block"]
def jorBlock (k : ℕ) (μ : F) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i j => if i = j then μ else if (j : ℕ) = i + 1 then 1 else 0

/-- `J_k(λ) = λ I_k + N_k`. -/
theorem jorBlock_eq (k : ℕ) (μ : F) : jorBlock k μ = μ • 1 + jorBlock k 0 := by
  ext i j
  by_cases h : i = j
  · simp [jorBlock, h]
  · simp [jorBlock, h, Matrix.one_apply_ne h]

/-- A Jordan matrix is a block diagonal matrix
`J = J_(k_1)(λ_1) ⊕ ... ⊕ J_(k_s)(λ_s)`, in which the `λ_i` need not be distinct. A Jordan
form of an operator `T` is a Jordan matrix that is the matrix of `T` in some basis of `V`. Such
a basis is a Jordan basis for `T`. A Jordan form of a square matrix `A` is a Jordan matrix
similar to `A`.

In Lean: `jorMatrix bs` is the Jordan matrix of the list `bs` of the pairs `(k_i, λ_i)`, and
`JorForm T bs` says that it is a Jordan form of `T`. -/
@[book "def:jor-form"]
def jorMatrix (bs : List (ℕ × F)) :
    Matrix (Σ i : Fin bs.length, Fin (bs.get i).1) (Σ i : Fin bs.length, Fin (bs.get i).1) F :=
  Matrix.blockDiagonal' fun i => jorBlock (bs.get i).1 (bs.get i).2

/-- The Jordan matrix of `bs` is a Jordan form of `T`: it is the matrix of `T` in some basis. -/
@[book "def:jor-form"]
def JorForm (T : Module.End F V) (bs : List (ℕ × F)) : Prop :=
  ∃ b : Basis (Σ i : Fin bs.length, Fin (bs.get i).1) F V,
    LinearMap.toMatrix b b T = jorMatrix bs

/-- Let `a, b` be real with `b ≠ 0`, let `C = [a, -b; b, a]`, and let `k ≥ 1`. The real Jordan
block `C_k(a, b)` is the `2k × 2k` matrix with `k` copies of `C` on its block diagonal, `I_2` in
each block position `(i, i+1)`, and `0` elsewhere. A real Jordan form is a block diagonal matrix
whose blocks are Jordan blocks `J_k(λ)` with `λ` real and real Jordan blocks `C_k(a, b)`.

In Lean: the rows and columns of `C_k(a, b)` are the pairs `(i, r)`, with `i` the block and `r`
the row in the block. The real Jordan form is not defined here. -/
@[book "def:jor-real-form"]
def jorRealBlock (k : ℕ) (a b : ℝ) : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then !![a, -b; b, a] p.2 q.2
    else if (q.1 : ℕ) = p.1 + 1 then (1 : Matrix (Fin 2) (Fin 2) ℝ) p.2 q.2 else 0

end Math3.A2
