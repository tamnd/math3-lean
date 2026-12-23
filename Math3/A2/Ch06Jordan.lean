/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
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
* Each nilpotent operator has a chain basis.
* Over an algebraically closed field each operator has a Jordan form, and each complex square
  matrix is similar to a Jordan matrix.
* The number of blocks of each size and eigenvalue is given by the ranks of the powers of
  `T - λ`, so the Jordan form is unique up to the order of its blocks.

The decomposition into generalized eigenspaces, the independence of a chain, dot diagrams,
parts 1 to 3 of the existence theorem, the similarity test, the nilpotent classes, the perturbed
block, the powers and the exponential of a block, the stability test, the determinant of an
exponential and the real Jordan form theorem are not stated here.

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
A chain basis is a basis `b` with `⇑b = jorChains N k u`. -/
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


/-! ### Chain bases -/

/-- `N (N^a x) = N^(a+1) x`. -/
theorem jor_apply_pow (N : Module.End F V) (a : ℕ) (x : V) : N ((N ^ a) x) = (N ^ (a + 1)) x := by
  rw [pow_succ', Module.End.mul_apply]

/-- `N^a (N x) = N^(a+1) x`. -/
theorem jor_pow_apply (N : Module.End F V) (a : ℕ) (x : V) : (N ^ a) (N x) = (N ^ (a + 1)) x := by
  rw [pow_succ, Module.End.mul_apply]

/-- The powers of a restriction act as the powers of the operator. -/
theorem jor_pow_restrict_apply (N : Module.End F V) {p : Submodule F V} (h : ∀ x ∈ p, N x ∈ p)
    (m : ℕ) (x : p) : (((N.restrict h) ^ m) x : V) = (N ^ m) x := by
  rw [Module.End.pow_restrict, LinearMap.restrict_coe_apply]

/-- The vectors of several chains: the chain of `u i` of length `k i`, for each `i`. -/
def jorChains {ι : Type*} (N : Module.End F V) (k : ι → ℕ) (u : ι → V) : (Σ i, Fin (k i)) → V :=
  fun p => jorChain N (u p.1) (k p.1) p.2

/-- `N` sends the first vector of a chain to `0`. -/
theorem jorChain_apply_zero (N : Module.End F V) (u : V) (k : ℕ) (h : 0 < k)
    (hu : (N ^ k) u = 0) : N (jorChain N u k ⟨0, h⟩) = 0 := by
  change N ((N ^ (k - 1 - 0)) u) = 0
  rw [jor_apply_pow, Nat.sub_zero, Nat.sub_add_cancel h, hu]

/-- `N` sends each other vector of a chain to the vector before it. -/
theorem jorChain_apply_succ (N : Module.End F V) (u : V) (k j : ℕ) (h : j + 1 < k) :
    N (jorChain N u k ⟨j + 1, h⟩) = jorChain N u k ⟨j, by omega⟩ := by
  change N ((N ^ (k - 1 - (j + 1))) u) = (N ^ (k - 1 - j)) u
  rw [jor_apply_pow, show k - 1 - (j + 1) + 1 = k - 1 - j by omega]

/-- If the vectors of a family `v` span `C`, then their images span a space that contains `C`. -/
theorem jor_le_span_coe {ι : Type*} {C : Submodule F V} (v : ι → C)
    (hv : Submodule.span F (Set.range v) = ⊤) :
    C ≤ Submodule.span F (Set.range fun i => (v i : V)) := by
  intro x hx
  have h : (⟨x, hx⟩ : C) ∈ Submodule.span F (Set.range v) := by
    rw [hv]
    exact Submodule.mem_top
  have h2 := Submodule.mem_map_of_mem (f := C.subtype) h
  rw [Submodule.map_span, ← Set.range_comp] at h2
  exact h2

/-- On the zero space, the empty family of chains spans. -/
theorem jor_chains_subsingleton (W : Type*) [AddCommGroup W] [Module F W] [Subsingleton W]
    (N : Module.End F W) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ) (u : ι → W), (∀ i, 1 ≤ k i) ∧
      (∀ i, (N ^ k i) (u i) = 0) ∧ Fintype.card (Σ i, Fin (k i)) = finrank F W ∧
      Submodule.span F (Set.range (jorChains N k u)) = ⊤ := by
  refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun i => i.elim, ?_, ?_⟩
  · rw [Module.finrank_zero_of_subsingleton, Fintype.card_eq_zero_iff]
    exact ⟨fun p => p.1.elim⟩
  · refine eq_top_iff.2 fun x _ => ?_
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _

universe u in
/-- The chain bases, in the form used for the induction on the dimension: a nilpotent operator
on a space of dimension at most `d` has chains whose vectors span the space, and whose number is
the dimension. -/
theorem jor_chains_aux (d : ℕ) :
    ∀ (W : Type u) [AddCommGroup W] [Module F W] [FiniteDimensional F W] (N : Module.End F W),
      IsNilpotent N → finrank F W ≤ d →
      ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ) (u : ι → W), (∀ i, 1 ≤ k i) ∧
        (∀ i, (N ^ k i) (u i) = 0) ∧ Fintype.card (Σ i, Fin (k i)) = finrank F W ∧
        Submodule.span F (Set.range (jorChains N k u)) = ⊤ := by
  induction d with
  | zero =>
    intro W _ _ _ N _ hd
    have : Subsingleton W := Module.finrank_zero_iff.1 (Nat.le_zero.1 hd)
    exact jor_chains_subsingleton W N
  | succ d ih =>
    intro W _ _ _ N hN hd
    by_cases hW : Subsingleton W
    · exact jor_chains_subsingleton W N
    obtain ⟨n, hn⟩ := hN
    have hRN : ∀ x ∈ LinearMap.range N, N x ∈ LinearMap.range N :=
      fun x _ => LinearMap.mem_range_self N x
    have hRd : finrank F (LinearMap.range N) ≤ d := by
      have hRtop : LinearMap.range N ≠ ⊤ := by
        intro h
        apply hW
        have hs : Function.Surjective (N ^ n) := by
          rw [Module.End.coe_pow]
          exact (LinearMap.range_eq_top.1 h).iterate n
        refine ⟨fun x y => ?_⟩
        obtain ⟨x', rfl⟩ := hs x
        obtain ⟨y', rfl⟩ := hs y
        simp only [hn, LinearMap.zero_apply]
      have := Submodule.finrank_lt hRtop
      omega
    have hNR : IsNilpotent (N.restrict hRN) := by
      exact ⟨n, LinearMap.ext fun x => Subtype.ext ((jor_pow_restrict_apply N hRN n x).trans
        (congrArg (fun f : Module.End F W => f x) hn))⟩
    obtain ⟨ι', _, k', u', hk', hu', hcard', hspan'⟩ := ih _ (N.restrict hRN) hNR hRd
    have hpos : ∀ i, 0 < k' i := fun i => hk' i
    have huW : ∀ i, (N ^ k' i) (u' i : W) = 0 := fun i => by
      have h := congrArg Subtype.val (hu' i)
      rwa [jor_pow_restrict_apply, ZeroMemClass.coe_zero] at h
    have hw0 : ∀ i, ∃ y, N y = (u' i : W) := fun i => LinearMap.mem_range.1 (u' i).2
    choose w hw using hw0
    -- the old chains, seen in `W`
    have hold : ∀ i (j : ℕ) (hj : j < k' i),
        (jorChains (N.restrict hRN) k' u' ⟨i, ⟨j, hj⟩⟩).1 = (N ^ (k' i - 1 - j + 1)) (w i) := by
      intro i j hj
      change (((N.restrict hRN) ^ (k' i - 1 - j)) (u' i) : W) = _
      rw [jor_pow_restrict_apply, ← hw i, jor_pow_apply]
    have hli' := linearIndependent_of_top_le_span_of_card_eq_finrank hspan'.ge hcard'
    have htopli : LinearIndependent F
        (fun i => (jorChains (N.restrict hRN) k' u' ⟨i, ⟨0, hpos i⟩⟩).1) :=
      (hli'.comp (fun i => (⟨i, ⟨0, hpos i⟩⟩ : Σ i, Fin (k' i)))
        fun _ _ h => congrArg Sigma.fst h).map' _ (Submodule.ker_subtype _)
    obtain ⟨q, hq⟩ := Submodule.exists_isCompl
      (Submodule.span F (Set.range
        fun i => (jorChains (N.restrict hRN) k' u' ⟨i, ⟨0, hpos i⟩⟩).1))
    obtain ⟨t, ⟨cb⟩⟩ : ∃ t, Nonempty (Basis (Fin t) F ↥(q ⊓ LinearMap.ker N)) :=
      ⟨_, ⟨Module.finBasis F _⟩⟩
    have hTK : Submodule.span F (Set.range
        fun i => (jorChains (N.restrict hRN) k' u' ⟨i, ⟨0, hpos i⟩⟩).1) ≤ LinearMap.ker N := by
      refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
      rw [SetLike.mem_coe, LinearMap.mem_ker, hold, jor_apply_pow,
        show k' i - 1 - 0 + 1 + 1 = k' i + 1 by have := hpos i; omega, ← jor_pow_apply, hw i, huW]
    have hK : Submodule.span F (Set.range
        fun i => (jorChains (N.restrict hRN) k' u' ⟨i, ⟨0, hpos i⟩⟩).1) ⊔
          q ⊓ LinearMap.ker N = LinearMap.ker N := by
      rw [← sup_inf_assoc_of_le q hTK, hq.sup_eq_top, top_inf_eq]
    -- the new chains
    have hnew : ∀ i (j : ℕ) (hj : j < k' i + 1),
        jorChains N (Sum.elim (fun i => k' i + 1) fun _ => 1) (Sum.elim w fun l => (cb l : W))
          ⟨Sum.inl i, ⟨j, hj⟩⟩ = (N ^ (k' i - j)) (w i) := by
      intro i j hj
      change (N ^ (k' i + 1 - 1 - j)) (w i) = _
      rw [Nat.add_sub_cancel]
    have hnewr : ∀ l,
        jorChains N (Sum.elim (fun i => k' i + 1) fun _ => 1) (Sum.elim w fun l => (cb l : W))
          ⟨Sum.inr l, ⟨0, Nat.one_pos⟩⟩ = cb l := by
      intro l
      change (N ^ 0) (cb l : W) = _
      rw [pow_zero, Module.End.one_apply]
    have hRP : LinearMap.range N ≤ Submodule.span F (Set.range (jorChains N
        (Sum.elim (fun i => k' i + 1) fun _ => 1) (Sum.elim w fun l => (cb l : W)))) := by
      refine (jor_le_span_coe _ hspan').trans
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun p => ?_))
      obtain ⟨i, ⟨j, hj⟩⟩ := p
      rw [SetLike.mem_coe, hold, show k' i - 1 - j + 1 = k' i - j by omega,
        ← hnew i j (by omega)]
      exact Submodule.subset_span ⟨_, rfl⟩
    have hRNP : LinearMap.range N ≤ (Submodule.span F (Set.range (jorChains N
        (Sum.elim (fun i => k' i + 1) fun _ => 1) (Sum.elim w fun l => (cb l : W))))).map N := by
      refine (jor_le_span_coe _ hspan').trans
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun p => ?_))
      obtain ⟨i, ⟨j, hj⟩⟩ := p
      rw [SetLike.mem_coe, hold, show k' i - 1 - j + 1 = k' i - (j + 1) + 1 by omega,
        ← jor_apply_pow, ← hnew i (j + 1) (by omega)]
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, rfl⟩)
    have hCP : q ⊓ LinearMap.ker N ≤ Submodule.span F (Set.range (jorChains N
        (Sum.elim (fun i => k' i + 1) fun _ => 1) (Sum.elim w fun l => (cb l : W)))) := by
      refine (jor_le_span_coe cb cb.span_eq).trans
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun l => ?_))
      rw [SetLike.mem_coe, ← hnewr l]
      exact Submodule.subset_span ⟨_, rfl⟩
    have hKP : LinearMap.ker N ≤ Submodule.span F (Set.range (jorChains N
        (Sum.elim (fun i => k' i + 1) fun _ => 1) (Sum.elim w fun l => (cb l : W)))) := by
      rw [← hK]
      refine sup_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => hRP ?_)) hCP
      exact (jorChains (N.restrict hRN) k' u' ⟨i, ⟨0, hpos i⟩⟩).2
    refine ⟨ι' ⊕ Fin t, inferInstance, Sum.elim (fun i => k' i + 1) fun _ => 1,
      Sum.elim w fun l => (cb l : W), ?_, ?_, ?_, ?_⟩
    · rintro (i | l)
      · exact Nat.le_add_left 1 (k' i)
      · exact le_rfl
    · rintro (i | l)
      · change (N ^ (k' i + 1)) (w i) = 0
        rw [← jor_pow_apply, hw i, huW]
      · change (N ^ 1) (cb l : W) = 0
        rw [pow_one]
        exact LinearMap.mem_ker.1 (Submodule.mem_inf.1 (cb l).2).2
    · have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F (Set.range
        fun i => (jorChains (N.restrict hRN) k' u' ⟨i, ⟨0, hpos i⟩⟩).1)) (q ⊓ LinearMap.ker N)
      have h2 : Submodule.span F (Set.range
          fun i => (jorChains (N.restrict hRN) k' u' ⟨i, ⟨0, hpos i⟩⟩).1) ⊓
            (q ⊓ LinearMap.ker N) = ⊥ :=
        eq_bot_iff.2 (le_trans (inf_le_inf_left _ inf_le_left) hq.inf_eq_bot.le)
      rw [hK, h2, finrank_bot, finrank_span_eq_card htopli, Module.finrank_eq_card_basis cb,
        Fintype.card_fin] at h1
      have h3 := LinearMap.finrank_range_add_finrank_ker N
      rw [Fintype.card_sigma] at hcard' ⊢
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Fintype.card_fin, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hcard' ⊢
      omega
    · refine eq_top_iff.2 fun x _ => ?_
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 (hRNP (LinearMap.mem_range_self N x))
      have hxy : x - y ∈ LinearMap.ker N := by
        rw [LinearMap.mem_ker, map_sub, hyx, sub_self]
      have := Submodule.add_mem _ hy (hKP hxy)
      rwa [add_sub_cancel] at this

/-- Each nilpotent operator `N` on a finite-dimensional space `V ≠ {0}` has a chain basis.

In Lean: the chains are indexed by a finite type `ι`. The chain of `u i` has length `k i ≥ 1`,
with `N^(k i) (u i) = 0` and `N^(k i - 1) (u i) ≠ 0`, and the vectors of all the chains form a
basis `b` of `V`. The space need not be nonzero: for `V = {0}` the type `ι` is empty. -/
@[book "thm:jor-nilpotent-structure"]
theorem jor_nilpotent_structure [FiniteDimensional F V] (N : Module.End F V) (hN : IsNilpotent N) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ) (u : ι → V) (b : Basis (Σ i, Fin (k i)) F V),
      (∀ i, 1 ≤ k i) ∧ (∀ i, (N ^ k i) (u i) = 0) ∧ (∀ i, (N ^ (k i - 1)) (u i) ≠ 0) ∧
        ⇑b = jorChains N k u := by
  obtain ⟨ι, _, k, u, hk, hu, hcard, hspan⟩ := jor_chains_aux (finrank F V) V N hN le_rfl
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge hcard
  exact ⟨ι, inferInstance, k, u, Basis.mk hli hspan.ge, hk, hu,
    fun i => by
      have h := hli.ne_zero ⟨i, ⟨0, hk i⟩⟩
      change (N ^ (k i - 1 - 0)) (u i) ≠ 0 at h
      rwa [Nat.sub_zero] at h, Basis.coe_mk _ _⟩

/-! ### The matrix of a chain basis -/

/-- The coordinates of `μ i • b⟨i, 0⟩` are the column of a Jordan matrix. -/
theorem jor_repr_zero {ι : Type*} [DecidableEq ι] {k : ι → ℕ} (b : Basis (Σ i, Fin (k i)) F V)
    (μ : ι → F) (i : ι) (h : 0 < k i) (r : Σ i, Fin (k i)) :
    b.repr (μ i • b ⟨i, ⟨0, h⟩⟩) r =
      Matrix.blockDiagonal' (fun i => jorBlock (k i) (μ i)) r ⟨i, ⟨0, h⟩⟩ := by
  obtain ⟨i', ⟨a, ha⟩⟩ := r
  rcases eq_or_ne i' i with rfl | hi
  · rw [Matrix.blockDiagonal'_apply_eq]
    rcases a with _ | a
    · simp [jorBlock]
    · simp [jorBlock, (Nat.succ_ne_zero a).symm,
        (Nat.succ_ne_zero (a + 1)).symm]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hi]
    simp [Finsupp.single_apply, Ne.symm hi]

/-- The coordinates of `μ i • b⟨i, j+1⟩ + b⟨i, j⟩` are the column of a Jordan matrix. -/
theorem jor_repr_succ {ι : Type*} [DecidableEq ι] {k : ι → ℕ} (b : Basis (Σ i, Fin (k i)) F V)
    (μ : ι → F) (i : ι) (j : ℕ) (h : j + 1 < k i) (r : Σ i, Fin (k i)) :
    b.repr (μ i • b ⟨i, ⟨j + 1, h⟩⟩ + b ⟨i, ⟨j, by omega⟩⟩) r =
      Matrix.blockDiagonal' (fun i => jorBlock (k i) (μ i)) r ⟨i, ⟨j + 1, h⟩⟩ := by
  obtain ⟨i', ⟨a, ha⟩⟩ := r
  rcases eq_or_ne i' i with rfl | hi
  · rw [Matrix.blockDiagonal'_apply_eq]
    by_cases h1 : a = j + 1
    · subst h1
      simp [jorBlock, Finsupp.single_apply]
    · by_cases h2 : a = j
      · subst h2
        simp [jorBlock, Finsupp.single_apply]
      · simp [jorBlock, Finsupp.single_apply, h1, h2, Ne.symm h1, Ne.symm h2]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hi]
    simp [Finsupp.single_apply, Ne.symm hi]

/-- If `T b⟨i, 0⟩ = μ i • b⟨i, 0⟩` and `T b⟨i, j+1⟩ = μ i • b⟨i, j+1⟩ + b⟨i, j⟩`, then the
matrix of `T` in the basis `b` is the Jordan matrix with the blocks `J_(k i)(μ i)`. -/
theorem jor_toMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
    (T : Module.End F V) (b : Basis (Σ i, Fin (k i)) F V) (μ : ι → F)
    (hb0 : ∀ i (h : 0 < k i), T (b ⟨i, ⟨0, h⟩⟩) = μ i • b ⟨i, ⟨0, h⟩⟩)
    (hbs : ∀ i (j : ℕ) (h : j + 1 < k i),
      T (b ⟨i, ⟨j + 1, h⟩⟩) = μ i • b ⟨i, ⟨j + 1, h⟩⟩ + b ⟨i, ⟨j, by omega⟩⟩) :
    LinearMap.toMatrix b b T = Matrix.blockDiagonal' fun i => jorBlock (k i) (μ i) := by
  ext r ⟨i, ⟨_ | j, hj⟩⟩
  · rw [LinearMap.toMatrix_apply, hb0, jor_repr_zero]
  · rw [LinearMap.toMatrix_apply, hbs, jor_repr_succ]

/-- `T x = λ x + (T - λ) x`. -/
theorem jor_eq_smul_add (T : Module.End F V) (μ : F) (x : V) :
    T x = μ • x + (T - algebraMap F (Module.End F V) μ) x := by
  rw [LinearMap.sub_apply, Module.algebraMap_end_apply, add_sub_cancel]

/-- From chains of the operators `T - λ_i` whose vectors span `V`, and whose number is
`dim V`, the operator `T` has a Jordan form. -/
theorem jorForm_of_chains [FiniteDimensional F V] (T : Module.End F V) {ι : Type*} [Fintype ι]
    (k : ι → ℕ) (μ : ι → F) (u : ι → V) (hk : ∀ i, 1 ≤ k i)
    (hu : ∀ i, ((T - algebraMap F (Module.End F V) (μ i)) ^ k i) (u i) = 0)
    (hcard : Fintype.card (Σ i, Fin (k i)) = finrank F V)
    (hspan : ⊤ ≤ Submodule.span F (Set.range fun p : Σ i, Fin (k i) =>
      jorChain (T - algebraMap F (Module.End F V) (μ p.1)) (u p.1) (k p.1) p.2)) :
    ∃ bs : List (ℕ × F), (∀ p ∈ bs, 1 ≤ p.1) ∧ JorForm T bs := by
  obtain ⟨bs, f, hf⟩ : ∃ (bs : List (ℕ × F)) (f : Fin bs.length ≃ ι),
      ∀ m, bs.get m = (k (f m), μ (f m)) :=
    ⟨List.ofFn fun m => (k ((Fintype.equivFin ι).symm m), μ ((Fintype.equivFin ι).symm m)),
      (finCongr List.length_ofFn).trans (Fintype.equivFin ι).symm,
      fun m => by rw [List.get_ofFn]; rfl⟩
  have hk1 : ∀ m, (bs.get m).1 = k (f m) := fun m => by rw [hf]
  have hv : ∀ m (j : ℕ) (hj : j < (bs.get m).1),
      jorChain (T - algebraMap F (Module.End F V) (bs.get m).2) (u (f m)) (bs.get m).1 ⟨j, hj⟩ =
        ((T - algebraMap F (Module.End F V) (μ (f m))) ^ (k (f m) - 1 - j)) (u (f m)) := by
    intro m j hj
    change ((T - algebraMap F (Module.End F V) (bs.get m).2) ^ ((bs.get m).1 - 1 - j))
      (u (f m)) = _
    rw [hf]
  have hspan' : ⊤ ≤ Submodule.span F (Set.range fun p : Σ m : Fin bs.length, Fin (bs.get m).1 =>
      jorChain (T - algebraMap F (Module.End F V) (bs.get p.1).2) (u (f p.1)) (bs.get p.1).1
        p.2) := by
    refine hspan.trans (Submodule.span_mono ?_)
    rintro _ ⟨⟨i, ⟨j, hj⟩⟩, rfl⟩
    refine ⟨⟨f.symm i, ⟨j, by rw [hk1, f.apply_symm_apply]; exact hj⟩⟩, ?_⟩
    dsimp only
    rw [hv, f.apply_symm_apply]
    rfl
  have hcard' : Fintype.card (Σ m : Fin bs.length, Fin (bs.get m).1) = finrank F V := by
    rw [← hcard, Fintype.card_sigma, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← f.sum_comp k]
    exact Finset.sum_congr rfl fun m _ => hk1 m
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspan' hcard'
  refine ⟨bs, fun p hp => ?_, Basis.mk hli hspan', ?_⟩
  · obtain ⟨m, rfl⟩ := List.mem_iff_get.1 hp
    rw [hk1]
    exact hk _
  · have hu' : ∀ m, ((T - algebraMap F (Module.End F V) (bs.get m).2) ^ (bs.get m).1)
        (u (f m)) = 0 := fun m => by
      rw [hf]
      exact hu _
    refine jor_toMatrix_eq T _ (fun m => (bs.get m).2) (fun m h => ?_) fun m j h => ?_
    · rw [Basis.mk_apply, jor_eq_smul_add T (bs.get m).2, jorChain_apply_zero _ _ _ h (hu' m),
        add_zero]
    · rw [Basis.mk_apply, Basis.mk_apply, jor_eq_smul_add T (bs.get m).2, jorChain_apply_succ]

/-- Let `T` be an operator on a finite-dimensional space `V ≠ {0}` over `F`, and let `χ_T` split
over `F`. Then `T` has a Jordan form.

In Lean: the field `F` is algebraically closed, so that each `χ_T` splits, and the blocks of the
Jordan form have sizes at least `1`. Parts 1 to 3, on the diagonal entries, the number of blocks
and the largest block, are not stated here. -/
@[book "thm:jor-existence"]
theorem jor_existence [IsAlgClosed F] [FiniteDimensional F V] (T : Module.End F V) :
    ∃ bs : List (ℕ × F), (∀ p ∈ bs, 1 ≤ p.1) ∧ JorForm T bs := by
  classical
  have hint := DirectSum.isInternal_ne_bot_iff.2
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (independent_maxGenEigenspace T) (iSup_maxGenEigenspace_eq_top T))
  letI := (independent_maxGenEigenspace T).fintypeNeBotOfFiniteDimensional
  choose ι hι k u b hk hu _ hb using fun μ : {μ // T.maxGenEigenspace μ ≠ ⊥} =>
    jor_nilpotent_structure _ (isNilpotent_restrict_maxGenEigenspace_sub_algebraMap T μ.1)
  letI := hι
  refine jorForm_of_chains T (ι := Σ μ, ι μ) (fun p => k p.1 p.2) (fun p => p.1.1)
    (fun p => (u p.1 p.2 : V)) (fun p => hk p.1 p.2) (fun p => ?_) ?_ ?_
  · have h := (jor_pow_restrict_apply _ _ _ _).symm.trans (congrArg Subtype.val (hu p.1 p.2))
    rwa [ZeroMemClass.coe_zero] at h
  · rw [Module.finrank_eq_card_basis (hint.collectedBasis b)]
    exact Fintype.card_congr (Equiv.sigmaAssoc fun μ i => Fin (k μ i))
  · rw [← (hint.collectedBasis b).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨⟨μ, i, j⟩, rfl⟩
    refine ⟨⟨⟨μ, i⟩, j⟩, ?_⟩
    rw [DirectSum.IsInternal.collectedBasis_coe]
    change _ = ((b μ ⟨i, j⟩ : ↥(T.maxGenEigenspace μ.1)) : V)
    rw [hb μ]
    exact (jor_pow_restrict_apply _ _ _ _).symm

/-- Each square complex matrix `A` is similar to a Jordan matrix: `A = S J S⁻¹` for an invertible
complex `S` and a Jordan matrix `J`.

In Lean: the rows of `J` are numbered by the pairs `(i, r)`, with `i` the block and `r` the row in
the block, so `S` has the rows of `A` and the columns of `J`, and `S⁻¹` is the matrix `S'` with
`S S' = 1` and `S' S = 1`. -/
@[book "cor:jor-complex"]
theorem jor_complex (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ bs : List (ℕ × ℂ), (∀ p ∈ bs, 1 ≤ p.1) ∧
      ∃ (S : Matrix (Fin n) (Σ i : Fin bs.length, Fin (bs.get i).1) ℂ)
        (S' : Matrix (Σ i : Fin bs.length, Fin (bs.get i).1) (Fin n) ℂ),
        S * S' = 1 ∧ S' * S = 1 ∧ A = S * jorMatrix bs * S' := by
  obtain ⟨bs, hbs, b, hb⟩ := jor_existence (Matrix.toLin' A)
  refine ⟨bs, hbs, (Pi.basisFun ℂ (Fin n)).toMatrix b, b.toMatrix (Pi.basisFun ℂ (Fin n)),
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _, ?_⟩
  rw [← hb, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix,
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

/-! ### The uniqueness of the Jordan form -/

/-- The rank `r_m(λ) = rank (T - λ)^m`. -/
noncomputable def jorRank (T : Module.End F V) (μ : F) (m : ℕ) : ℕ :=
  finrank F (LinearMap.range ((T - algebraMap F (Module.End F V) μ) ^ m))

/-- For a basis of chains with the eigenvalues `lam i`, the range of `(T - λ)^m` is spanned by
the vectors of the blocks with `lam i ≠ λ`, and by the vectors `b⟨i, j⟩` with `lam i = λ` and
`j + m < k i`. -/
theorem jor_range_pow {ι : Type*} {k : ι → ℕ} (T : Module.End F V)
    (b : Basis (Σ i, Fin (k i)) F V) (lam : ι → F)
    (hb0 : ∀ i (h : 0 < k i), T (b ⟨i, ⟨0, h⟩⟩) = lam i • b ⟨i, ⟨0, h⟩⟩)
    (hbs : ∀ i (j : ℕ) (h : j + 1 < k i),
      T (b ⟨i, ⟨j + 1, h⟩⟩) = lam i • b ⟨i, ⟨j + 1, h⟩⟩ + b ⟨i, ⟨j, by omega⟩⟩)
    (μ : F) (m : ℕ) :
    LinearMap.range ((T - algebraMap F (Module.End F V) μ) ^ m) =
      Submodule.span F (Set.range fun p : {p : Σ i, Fin (k i) //
        lam p.1 ≠ μ ∨ (p.2 : ℕ) + m < k p.1} => b p.1) := by
  obtain ⟨N, hN⟩ : ∃ N, N = T - algebraMap F (Module.End F V) μ := ⟨_, rfl⟩
  rw [← hN]
  have hN0 : ∀ i (h : 0 < k i), N (b ⟨i, ⟨0, h⟩⟩) = (lam i - μ) • b ⟨i, ⟨0, h⟩⟩ :=
    fun i h => by rw [hN, LinearMap.sub_apply, Module.algebraMap_end_apply, hb0, sub_smul]
  have hNs : ∀ i (j : ℕ) (h : j + 1 < k i),
      N (b ⟨i, ⟨j + 1, h⟩⟩) = (lam i - μ) • b ⟨i, ⟨j + 1, h⟩⟩ + b ⟨i, ⟨j, by omega⟩⟩ :=
    fun i j h => by
      rw [hN, LinearMap.sub_apply, Module.algebraMap_end_apply, hbs, sub_smul,
        add_sub_right_comm]
  have hmem : ∀ m' p, (lam p.1 ≠ μ ∨ (p.2 : ℕ) + m' < k p.1) →
      b p ∈ Submodule.span F (Set.range fun q : {p : Σ i, Fin (k i) //
        lam p.1 ≠ μ ∨ (p.2 : ℕ) + m' < k p.1} => b q.1) :=
    fun _ p hp => Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩
  have hstep : ∀ m' x, x ∈ LinearMap.range (N ^ m') → N x ∈ LinearMap.range (N ^ (m' + 1)) := by
    intro m' x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hx
    exact LinearMap.mem_range.2 ⟨y, (jor_apply_pow N m' y).symm⟩
  have hne : ∀ i, lam i ≠ μ → ∀ m' (j : ℕ) (hj : j < k i),
      b ⟨i, ⟨j, hj⟩⟩ ∈ LinearMap.range (N ^ m') := by
    intro i hi m'
    have hc : lam i - μ ≠ 0 := sub_ne_zero.2 hi
    induction m' with
    | zero =>
      intro j hj
      rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id]
      exact Submodule.mem_top
    | succ m' ih =>
      intro j
      induction j with
      | zero =>
        intro hj
        have h := hstep m' _ (Submodule.smul_mem _ (lam i - μ)⁻¹ (ih 0 hj))
        rwa [map_smul, hN0, smul_smul, inv_mul_cancel₀ hc, one_smul] at h
      | succ j jh =>
        intro hj
        have h1 := hstep m' _ (Submodule.smul_mem _ (lam i - μ)⁻¹ (ih (j + 1) hj))
        rw [map_smul, hNs, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
        have h2 := Submodule.sub_mem _ h1 (Submodule.smul_mem _ (lam i - μ)⁻¹ (jh (by omega)))
        rwa [add_sub_cancel_right] at h2
  have heq : ∀ i, lam i = μ → ∀ m' (j : ℕ) (h : j + m' < k i),
      (N ^ m') (b ⟨i, ⟨j + m', h⟩⟩) = b ⟨i, ⟨j, by omega⟩⟩ := by
    intro i hi m'
    induction m' with
    | zero =>
      intro j h
      simp only [pow_zero, Module.End.one_apply, Nat.add_zero]
    | succ m' ih =>
      intro j h
      have e : (⟨i, ⟨j + (m' + 1), h⟩⟩ : Σ i, Fin (k i)) = ⟨i, ⟨j + m' + 1, by omega⟩⟩ := rfl
      rw [e, pow_succ, Module.End.mul_apply, hNs, hi, sub_self, zero_smul, zero_add, ih]
  apply le_antisymm
  · induction m with
    | zero =>
      refine le_top.trans ?_
      rw [← b.span_eq]
      exact Submodule.span_mono (Set.range_subset_iff.2 fun p =>
        ⟨⟨p, Or.inr (by have := p.2.isLt; omega)⟩, rfl⟩)
    | succ m ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp]
      refine (Submodule.map_mono ih).trans ?_
      rw [Submodule.map_span]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨⟨⟨i, ⟨j, hj⟩⟩, hp⟩, rfl⟩, rfl⟩
      dsimp only at hp
      rw [SetLike.mem_coe]
      rcases j with _ | j
      · rw [hN0]
        by_cases hi : lam i = μ
        · rw [hi, sub_self, zero_smul]
          exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (hmem (m + 1) _ (Or.inl hi))
      · rw [hNs]
        by_cases hi : lam i = μ
        · have h := hp.resolve_left fun h => h hi
          rw [hi, sub_self, zero_smul, zero_add]
          exact hmem (m + 1) _ (Or.inr (by dsimp only; omega))
        · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem (m + 1) _ (Or.inl hi)))
            (hmem (m + 1) _ (Or.inl hi))
  · refine Submodule.span_le.2 (Set.range_subset_iff.2 ?_)
    rintro ⟨⟨i, ⟨j, hj⟩⟩, hp⟩
    dsimp only at hp ⊢
    by_cases hi : lam i = μ
    · have h := hp.resolve_left fun h => h hi
      exact LinearMap.mem_range.2 ⟨_, heq i hi m j h⟩
    · exact hne i hi m j hj

/-- For a basis of chains with the eigenvalues `lam i`, the rank of `(T - λ)^m` is the rank of
`(T - λ)^(m+1)` plus the number of blocks with `lam i = λ` and `k i ≥ m + 1`. -/
theorem jor_count {ι : Type*} [Fintype ι] {k : ι → ℕ} (T : Module.End F V)
    (b : Basis (Σ i, Fin (k i)) F V) (lam : ι → F)
    (hb0 : ∀ i (h : 0 < k i), T (b ⟨i, ⟨0, h⟩⟩) = lam i • b ⟨i, ⟨0, h⟩⟩)
    (hbs : ∀ i (j : ℕ) (h : j + 1 < k i),
      T (b ⟨i, ⟨j + 1, h⟩⟩) = lam i • b ⟨i, ⟨j + 1, h⟩⟩ + b ⟨i, ⟨j, by omega⟩⟩)
    (μ : F) (m : ℕ) :
    finrank F (LinearMap.range ((T - algebraMap F (Module.End F V) μ) ^ m)) =
      finrank F (LinearMap.range ((T - algebraMap F (Module.End F V) μ) ^ (m + 1))) +
        Nat.card {i // lam i = μ ∧ m + 1 ≤ k i} := by
  classical
  have hc : ∀ m', finrank F (LinearMap.range ((T - algebraMap F (Module.End F V) μ) ^ m')) =
      (Finset.univ.filter fun p : Σ i, Fin (k i) => lam p.1 ≠ μ ∨ (p.2 : ℕ) + m' < k p.1).card := by
    intro m'
    rw [jor_range_pow T b lam hb0 hbs μ m', ← Fintype.card_subtype]
    exact finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)
  have hsplit : (Finset.univ.filter fun p : Σ i, Fin (k i) =>
      lam p.1 ≠ μ ∨ (p.2 : ℕ) + m < k p.1) =
      (Finset.univ.filter fun p : Σ i, Fin (k i) => lam p.1 ≠ μ ∨ (p.2 : ℕ) + (m + 1) < k p.1) ∪
        Finset.univ.filter fun p : Σ i, Fin (k i) => lam p.1 = μ ∧ (p.2 : ℕ) + (m + 1) = k p.1 := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · by_cases hi : lam p.1 = μ
        · by_cases h' : (p.2 : ℕ) + (m + 1) < k p.1
          · exact Or.inl (Or.inr h')
          · exact Or.inr ⟨hi, by omega⟩
        · exact Or.inl (Or.inl hi)
    · rintro ((h | h) | ⟨_, h⟩)
      · exact Or.inl h
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
  have hdisj : Disjoint
      (Finset.univ.filter fun p : Σ i, Fin (k i) => lam p.1 ≠ μ ∨ (p.2 : ℕ) + (m + 1) < k p.1)
      (Finset.univ.filter fun p : Σ i, Fin (k i) =>
        lam p.1 = μ ∧ (p.2 : ℕ) + (m + 1) = k p.1) := by
    refine Finset.disjoint_filter.2 fun p _ h1 h2 => ?_
    rcases h1 with h1 | h1
    · exact h1 h2.1
    · have := h2.2
      omega
  have hbij : (Finset.univ.filter fun p : Σ i, Fin (k i) =>
      lam p.1 = μ ∧ (p.2 : ℕ) + (m + 1) = k p.1).card =
      (Finset.univ.filter fun i => lam i = μ ∧ m + 1 ≤ k i).card := by
    refine Finset.card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p hp p' hp' h => ?_)
      fun i hi => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, by have := hp.2; omega⟩
    · obtain ⟨i, ⟨j, hj⟩⟩ := p
      obtain ⟨i', ⟨j', hj'⟩⟩ := p'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
      dsimp only at h
      subst h
      have : j = j' := by
        have := hp.2
        have := hp'.2
        omega
      subst this
      rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i, ⟨k i - (m + 1), by have := hi.2; omega⟩⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hi.1, by have := hi.2; omega⟩
  rw [hc, hc, hsplit, Finset.card_union_of_disjoint hdisj, hbij, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- A Jordan basis of `T` is a basis of chains: `T b⟨i, 0⟩ = λ_i b⟨i, 0⟩` and
`T b⟨i, j+1⟩ = λ_i b⟨i, j+1⟩ + b⟨i, j⟩`. -/
theorem jorForm_shift {T : Module.End F V} {bs : List (ℕ × F)}
    {b : Basis (Σ i : Fin bs.length, Fin (bs.get i).1) F V}
    (hb : LinearMap.toMatrix b b T = jorMatrix bs) :
    (∀ i (h : 0 < (bs.get i).1), T (b ⟨i, ⟨0, h⟩⟩) = (bs.get i).2 • b ⟨i, ⟨0, h⟩⟩) ∧
      ∀ i (j : ℕ) (h : j + 1 < (bs.get i).1),
        T (b ⟨i, ⟨j + 1, h⟩⟩) = (bs.get i).2 • b ⟨i, ⟨j + 1, h⟩⟩ + b ⟨i, ⟨j, by omega⟩⟩ := by
  constructor
  · intro i h
    refine b.repr.injective (Finsupp.ext fun r => ?_)
    rw [← LinearMap.toMatrix_apply, hb]
    exact (jor_repr_zero b (fun i => (bs.get i).2) i h r).symm
  · intro i j h
    refine b.repr.injective (Finsupp.ext fun r => ?_)
    rw [← LinearMap.toMatrix_apply, hb]
    exact (jor_repr_succ b (fun i => (bs.get i).2) i j h r).symm

/-- In a Jordan form of `T`, `r_m(λ) = r_(m+1)(λ) + #(blocks with eigenvalue λ and size at least
m + 1)`. -/
theorem jordan_form_count {T : Module.End F V} {bs : List (ℕ × F)} (h : JorForm T bs) (μ : F)
    (m : ℕ) :
    jorRank T μ m = jorRank T μ (m + 1) +
      Nat.card {i : Fin bs.length // (bs.get i).2 = μ ∧ m + 1 ≤ (bs.get i).1} := by
  obtain ⟨b, hb⟩ := h
  exact jor_count T b (fun i => (bs.get i).2) (jorForm_shift hb).1 (jorForm_shift hb).2 μ m

/-- The blocks of size at least `s` are the blocks of size `s` and the blocks of size at least
`s + 1`. -/
theorem jor_card_split (l : List (ℕ × F)) (μ : F) (s : ℕ) :
    Nat.card {i : Fin l.length // (l.get i).2 = μ ∧ s ≤ (l.get i).1} =
      Nat.card {i : Fin l.length // (l.get i).2 = μ ∧ (l.get i).1 = s} +
        Nat.card {i : Fin l.length // (l.get i).2 = μ ∧ s + 1 ≤ (l.get i).1} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : (l.get i).1 = s
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.ge⟩
      · exact ⟨h1, by omega⟩
  · refine Finset.disjoint_filter.2 fun i _ h1 h2 => ?_
    have := h1.2
    have := h2.2
    omega

/-- Two Jordan forms of `T`, with blocks of sizes at least `1`, have the same blocks. -/
theorem jordan_form_unique {T : Module.End F V} {bs bs' : List (ℕ × F)} (h : JorForm T bs)
    (h' : JorForm T bs') (hbs : ∀ p ∈ bs, 1 ≤ p.1) (hbs' : ∀ p ∈ bs', 1 ≤ p.1) :
    bs.Perm bs' := by
  classical
  have hcount : ∀ (l : List (ℕ × F)) (s : ℕ) (μ : F),
      Nat.card {i : Fin l.length // l.get i = (s, μ)} =
        Nat.card {i : Fin l.length // (l.get i).2 = μ ∧ (l.get i).1 = s} :=
    fun l s μ => Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨fun hi => ⟨by rw [hi], by rw [hi]⟩, fun hi => Prod.ext hi.2 hi.1⟩)
  have hzero : ∀ (l : List (ℕ × F)) (μ : F), (∀ p ∈ l, 1 ≤ p.1) →
      Nat.card {i : Fin l.length // l.get i = (0, μ)} = 0 := by
    intro l μ hl
    rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨i, hi⟩ => ?_⟩
    have := hl _ (List.mem_iff_get.2 ⟨i, rfl⟩)
    rw [hi] at this
    exact Nat.not_succ_le_zero 0 this
  refine List.perm_iff_count.2 fun a => ?_
  obtain ⟨s, μ⟩ := a
  rw [← List.ofFn_get bs, ← List.ofFn_get bs', List.count_ofFn, List.count_ofFn,
    ← Fintype.card_subtype, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card]
  rcases s with _ | s
  · rw [hzero bs μ hbs, hzero bs' μ hbs']
  · have c1 := jordan_form_count h μ s
    have c2 := jordan_form_count h μ (s + 1)
    have c3 := jordan_form_count h' μ s
    have c4 := jordan_form_count h' μ (s + 1)
    have c5 := jor_card_split bs μ (s + 1)
    have c6 := jor_card_split bs' μ (s + 1)
    rw [hcount, hcount]
    omega

/-- Let `J` be a Jordan form of `T`, let `λ` be in `F` and let `k ≥ 1`. The number of blocks of
`J` with eigenvalue `λ` and size at least `k` is `r_(k-1)(λ) - r_k(λ)`, and the number with size
exactly `k` is `r_(k-1)(λ) - 2 r_k(λ) + r_(k+1)(λ)`. So two Jordan forms of `T` have the same
blocks, and differ only in their order.

In Lean: `r_m(λ)` is `jorRank T λ m`, the rank of `(T - λ)^m`. The blocks of the Jordan forms
have sizes at least `1`, and "the same blocks in another order" is `List.Perm`. -/
@[book "thm:jor-uniqueness"]
theorem jor_uniqueness {T : Module.End F V} {bs : List (ℕ × F)} (h : JorForm T bs) (μ : F)
    (k : ℕ) (hk : 1 ≤ k) :
    Nat.card {i : Fin bs.length // (bs.get i).2 = μ ∧ k ≤ (bs.get i).1} =
        jorRank T μ (k - 1) - jorRank T μ k ∧
      (Nat.card {i : Fin bs.length // (bs.get i).2 = μ ∧ (bs.get i).1 = k} : ℤ) =
        jorRank T μ (k - 1) - 2 * jorRank T μ k + jorRank T μ (k + 1) ∧
      ∀ bs' : List (ℕ × F), JorForm T bs' → (∀ p ∈ bs, 1 ≤ p.1) → (∀ p ∈ bs', 1 ≤ p.1) →
        bs.Perm bs' := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have c1 := jordan_form_count h μ k
  have c2 := jordan_form_count h μ (k + 1)
  have c3 := jor_card_split bs μ (k + 1)
  rw [Nat.add_sub_cancel]
  exact ⟨by omega, by omega, fun bs' h' hbs hbs' => jordan_form_unique h h' hbs hbs'⟩

end Math3.A2
