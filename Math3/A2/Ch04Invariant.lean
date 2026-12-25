/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Projection
import Math3.Core

/-!
# A2 Chapter 4: invariant subspaces

This module states and proves the results of Chapter 4 of the volume A2.

* Direct sums of a family of subspaces, the tests for a direct sum, and the external direct sum.
* Complements and projections, and the match of projections with pairs of complements.
* Invariant subspaces, invariant lines, restrictions, sums and intersections.
* The quotient operator, the determinant of a block triangular matrix and the factors of the
  characteristic polynomial.
* Commuting operators keep the kernel, the image and the eigenspaces of each other.

The block form of the matrix of an operator, the flags and the triangularization, the
orthogonal projections, the families of projections, the invariant subspace of a vector, the
common eigenvector and the simultaneous triangularization and diagonalization are not stated
here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A2

open Module Submodule LinearMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-! ### Direct sums -/

/-- Let `V_1, ..., V_k` be subspaces of `V`. The sum is a direct sum of subspaces when each
vector of it can be written as `v_1 + ... + v_k`, with `v_j` in `V_j`, in only one way.

In Lean: the sum is direct when the sum map on the finite families `Π₀ i, Vs i` is one to one.
By `inv_direct_sum_family`, this is Mathlib's `iSupIndep Vs`. -/
@[book "def:inv-direct-sum-family"]
def InvDirect {ι : Type*} [DecidableEq ι] (Vs : ι → Submodule F V) : Prop :=
  Function.Injective (DFinsupp.lsum ℕ fun i => (Vs i).subtype)

/-- A direct sum is Mathlib's `iSupIndep Vs`. -/
theorem inv_direct_sum_family {ι : Type*} [DecidableEq ι] (Vs : ι → Submodule F V) :
    iSupIndep Vs ↔ InvDirect Vs :=
  iSupIndep_iff_dfinsupp_lsum_injective Vs

/-- Let `V_1, ..., V_k` be subspaces of `V`. The sum is direct exactly when
`v_1 + ... + v_k = 0` with `v_j` in `V_j` gives `v_j = 0` for each `j`. For two subspaces of
finite dimension, it is direct exactly when `dim (V_1 + V_2) = dim V_1 + dim V_2`.

In Lean: the tests 1 and 2 for a family, and the test 4 for two subspaces.

Partial: Test 3 is left out, and test 4 is proved only for two subspaces. -/
theorem inv_direct_sum_many {ι : Type*} (Vs : ι → Submodule F V) (U W : Submodule F V)
    [FiniteDimensional F U] [FiniteDimensional F W] :
    (iSupIndep Vs ↔ ∀ (s : Finset ι) (v : ι → V),
      (∀ i ∈ s, v i ∈ Vs i) → ∑ i ∈ s, v i = 0 → ∀ i ∈ s, v i = 0) ∧
    (Disjoint U W ↔ finrank F ↥(U ⊔ W) = finrank F U + finrank F W) := by
  refine ⟨iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero Vs, ?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [disjoint_iff]
  constructor
  · intro hd
    rw [hd, finrank_bot] at h
    omega
  · intro hd
    have h0 : finrank F ↥(U ⊓ W) = 0 := by omega
    exact Submodule.finrank_eq_zero.1 h0

/-- Let `V_1, ..., V_k` be vector spaces over `F`. Their external direct sum is the set of lists
`(v_1, ..., v_k)`, with the sum and the multiples taken entry by entry.

In Lean: the external direct sum is the space of functions `Π i, Vs i`. -/
@[book "def:inv-external-direct-sum"]
abbrev InvExternal {ι : Type*} (Vs : ι → Type*) : Type _ :=
  Π i, Vs i

/-- The sum and the multiples in `Π i, Vs i` are taken entry by entry. -/
theorem inv_external_direct_sum {ι : Type*} {Vs : ι → Type*} [∀ i, AddCommGroup (Vs i)]
    [∀ i, Module F (Vs i)] (v w : Π i, Vs i) (a : F) (i : ι) :
    (v + w) i = v i + w i ∧ (a • v) i = a • v i :=
  ⟨rfl, rfl⟩

/-- Let `V_1, ..., V_k` be subspaces of `V`. The map `σ(v_1, ..., v_k) = v_1 + ... + v_k` from
the external direct sum to `V` is linear, and its image is `V_1 + ... + V_k`. It is one to one
exactly when the sum is direct.

In Lean: `σ` is `DFinsupp.lsum ℕ fun i => (Vs i).subtype`, linear by its type. -/
@[book "prop:inv-internal-external"]
theorem inv_internal_external {ι : Type*} [DecidableEq ι] (Vs : ι → Submodule F V) :
    range (DFinsupp.lsum ℕ fun i => (Vs i).subtype) = ⨆ i, Vs i ∧
      (Function.Injective (DFinsupp.lsum ℕ fun i => (Vs i).subtype) ↔ iSupIndep Vs) :=
  ⟨(iSup_eq_range_dfinsupp_lsum Vs).symm, (iSupIndep_iff_dfinsupp_lsum_injective Vs).symm⟩

/-! ### Complements and projections -/

/-- Let `U` be a subspace of `V`. A subspace `W` of `V` is a complement of `U` when
`V = U ⊕ W`.

In Lean: `W` is a complement of `U` when `U ⊓ W = ⊥` and `U ⊔ W = ⊤`. By `inv_complement`, this
is Mathlib's `IsCompl U W`. -/
@[book "def:inv-complement"]
def InvComplement (U W : Submodule F V) : Prop :=
  U ⊓ W = ⊥ ∧ U ⊔ W = ⊤

/-- A complement is Mathlib's `IsCompl`. -/
theorem inv_complement (U W : Submodule F V) : IsCompl U W ↔ InvComplement U W := by
  unfold InvComplement
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]

/-- Let `V` be finite-dimensional. Each subspace `U` of `V` has a complement, and each
complement of `U` has dimension `dim V - dim U`. -/
@[book "thm:inv-complement-exists"]
theorem inv_complement_exists [FiniteDimensional F V] (U : Submodule F V) :
    (∃ W : Submodule F V, IsCompl U W) ∧
      ∀ W : Submodule F V, IsCompl U W → finrank F W = finrank F V - finrank F U := by
  refine ⟨U.exists_isCompl, fun W h => ?_⟩
  have := Submodule.finrank_add_eq_of_isCompl h
  omega

/-- A linear map `P : V → V` is a projection when `P² = P`.

In Lean: by `inv_projection`, a projection is an idempotent element `IsIdempotentElem P`. -/
@[book "def:inv-projection"]
def InvProjection (P : V →ₗ[F] V) : Prop :=
  P ∘ₗ P = P

/-- A projection is an idempotent element. -/
theorem inv_projection (P : V →ₗ[F] V) : IsIdempotentElem P ↔ InvProjection P :=
  Iff.rfl

/-- 1. Let `V = U ⊕ W`, and let `P` be the projection onto `U` along `W`. Then `P` is a
projection, with image `U` and kernel `W`. 2. Let `P` be a projection on `V`. Then
`V = im P ⊕ ker P`, and `P` is the projection onto `im P` along `ker P`. 3. The map `I - P` is
also a projection, with image `ker P` and kernel `im P`. So the projections on `V` match the
pairs `(U, W)` with `V = U ⊕ W`.

In Lean: the projection onto `U` along `W` is `U.projection W h`.

Partial: The three numbered parts are proved. The closing sentence, that these two maps between
projections and pairs `(U, W)` are inverse to each other, is left out as a separate
statement. -/
@[book "thm:inv-projection-correspondence"]
theorem inv_projection_correspondence (U W : Submodule F V) (h : IsCompl U W)
    (P : V →ₗ[F] V) (hP : IsIdempotentElem P) :
    (IsIdempotentElem (U.projection W h) ∧ range (U.projection W h) = U ∧
      ker (U.projection W h) = W) ∧
    (∃ h' : IsCompl (range P) (ker P), P = (range P).projection (ker P) h') ∧
    (IsIdempotentElem (1 - P) ∧ range (1 - P) = ker P ∧ ker (1 - P) = range P) := by
  refine ⟨⟨isIdempotentElem_projection h, ?_, ker_projection h⟩,
    isIdempotentElem_iff_eq_projection_range_ker.1 hP, hP.one_sub, ?_, ?_⟩
  · ext x
    refine ⟨fun ⟨y, hy⟩ => hy ▸ ?_, fun hx => ⟨x, ?_⟩⟩
    · exact (U.projectionOnto W h y).2
    · exact projection_apply_of_mem_left h hx
  · ext x
    refine ⟨fun ⟨y, hy⟩ => ?_, fun hx => ⟨x, ?_⟩⟩
    · rw [mem_ker, ← hy, ← mul_apply_eq_comp, mul_sub, mul_one, hP.eq, sub_self,
        LinearMap.zero_apply]
    · rw [mem_ker] at hx
      simp [hx]
  · ext x
    rw [mem_ker, hP.mem_range_iff, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero,
      eq_comm]

/-! ### Invariant subspaces -/

/-- A subspace `U` of `V` is an invariant subspace of `T` when `Tu` is in `U` for each `u` in
`U`.

In Lean: by `inv_invariant_subspace`, the invariant subspaces of `T` form the sublattice
`T.invtSubmodule`. -/
@[book "def:inv-invariant-subspace"]
def InvInvariant (T : End F V) (U : Submodule F V) : Prop :=
  ∀ u ∈ U, T u ∈ U

/-- The invariant subspaces of `T` are the elements of `T.invtSubmodule`. -/
theorem inv_invariant_subspace (T : End F V) (U : Submodule F V) :
    U ∈ T.invtSubmodule ↔ InvInvariant T U :=
  Module.End.mem_invtSubmodule_iff_forall_mem_of_mem T

/-- Let `v ≠ 0`. The line `span(v)` is invariant under `T` exactly when `v` is an eigenvector
of `T`. -/
@[book "prop:inv-eigen-line"]
theorem inv_eigen_line (T : End F V) {v : V} (hv : v ≠ 0) :
    span F {v} ∈ T.invtSubmodule ↔ ∃ μ : F, T.HasEigenvector μ v := by
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  constructor
  · intro h
    obtain ⟨μ, hμ⟩ := mem_span_singleton.1 (h v (mem_span_singleton_self v))
    exact ⟨μ, Module.End.mem_eigenspace_iff.2 hμ.symm, hv⟩
  · rintro ⟨μ, hμ⟩ u hu
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 hu
    rw [map_smul, Module.End.mem_eigenspace_iff.1 hμ.1, smul_comm]
    exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self v))

/-- Let `U` be invariant under `T`. The restriction of `T` to `U` is the operator
`T|_U : U → U` given by `T|_U(u) = Tu`.

In Lean: the restriction is `T.restrict h`. -/
@[book "def:inv-restriction"]
abbrev invRestrict (T : End F V) {U : Submodule F V} (h : ∀ u ∈ U, T u ∈ U) : End F U :=
  T.restrict h

/-- The restriction sends `u` to `T u`. -/
theorem inv_restriction (T : End F V) {U : Submodule F V} (h : ∀ u ∈ U, T u ∈ U) (u : U) :
    (T.restrict h u : V) = T u :=
  rfl

/-- If `U` and `W` are invariant under `T`, then `U + W` and `U ∩ W` are invariant under `T`.
Each subspace that is invariant under `T` is invariant under `T - λ I` for each scalar `λ`, and
under `T²`. -/
@[book "prop:inv-sum-intersection"]
theorem inv_sum_intersection (T : End F V) {U W : Submodule F V} (hU : U ∈ T.invtSubmodule)
    (hW : W ∈ T.invtSubmodule) (c : F) :
    U ⊔ W ∈ T.invtSubmodule ∧ U ⊓ W ∈ T.invtSubmodule ∧ U ∈ (T - c • 1).invtSubmodule ∧
      U ∈ (T ^ 2).invtSubmodule := by
  refine ⟨T.invtSubmodule.supClosed hU hW, T.invtSubmodule.infClosed hU hW, ?_, ?_⟩ <;>
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem] at hU
  · rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro u hu
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    exact sub_mem (hU u hu) (smul_mem _ _ hu)
  · rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro u hu
    rw [pow_two, mul_apply_eq_comp]
    exact hU _ (hU u hu)

/-! ### Quotient operators and blocks -/

/-- Let `U` be invariant under `T`. The quotient operator `T/U : V/U → V/U` is given by
`(T/U)(v + U) = Tv + U`.

In Lean: the quotient operator is `U.mapQ U T h`. -/
@[book "def:inv-quotient-operator"]
abbrev invQuotOp (T : End F V) {U : Submodule F V} (h : U ≤ U.comap T) : End F (V ⧸ U) :=
  U.mapQ U T h

/-- The quotient operator sends `v + U` to `T v + U`. -/
theorem inv_quotient_operator (T : End F V) {U : Submodule F V} (h : U ≤ U.comap T) (v : V) :
    U.mapQ U T h (Submodule.Quotient.mk v) = Submodule.Quotient.mk (T v) :=
  rfl

/-- Let `A` be `m × m` and `D` be `k × k`. Then the determinant of the block matrix with blocks
`A`, `B`, `0`, `D` is `det A det D`. -/
@[book "lem:inv-block-det"]
theorem inv_block_det {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (A : Matrix m m F) (B : Matrix m k F) (D : Matrix k k F) :
    (Matrix.fromBlocks A B 0 D).det = A.det * D.det :=
  Matrix.det_fromBlocks_zero₂₁ A B D

/-- If `U` is invariant under `T`, then the characteristic polynomial of `T` is the product of
the characteristic polynomials of `T|_U` and of `T/U`.

In Lean: the form for the block matrix of `T`, with the blocks `A` of `T|_U` and `D` of
`T/U`.

Partial: That a basis of `V` that begins with a basis of `U` gives this block matrix is left out. -/
@[book "cor:inv-charpoly-factors"]
theorem inv_charpoly_factors {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    [DecidableEq k] (A : Matrix m m F) (B : Matrix m k F) (D : Matrix k k F) :
    (Matrix.fromBlocks A B 0 D).charpoly = A.charpoly * D.charpoly :=
  Matrix.charpoly_fromBlocks_zero₂₁ A B D

/-! ### Commuting operators -/

/-- Let `ST = TS`. Then `ker S`, `im S` and each eigenspace of `S` are invariant under `T`. -/
@[book "prop:inv-commuting-eigenspaces"]
theorem inv_commuting_eigenspaces {S T : End F V} (h : S * T = T * S) (μ : F) :
    ker S ∈ T.invtSubmodule ∧ range S ∈ T.invtSubmodule ∧
      S.eigenspace μ ∈ T.invtSubmodule := by
  simp only [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  refine ⟨fun v hv => ?_, fun v ⟨w, hw⟩ => ⟨T w, ?_⟩, fun v hv => ?_⟩
  · rw [mem_ker] at hv ⊢
    rw [← mul_apply_eq_comp, h, mul_apply_eq_comp, hv, map_zero]
  · rw [← hw, ← mul_apply_eq_comp, h, mul_apply_eq_comp]
  · rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [← mul_apply_eq_comp, h, mul_apply_eq_comp, hv, map_smul]

end Math3.A2
