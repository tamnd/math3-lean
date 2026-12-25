/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Rank
import Math3.Core

/-!
# A2 Chapter 3: duality

This module states and proves the results of Chapter 3 of the volume A2.

* Linear functionals and the dual space, the dual basis and the expansions in it.
* The evaluation map into the double dual: it is one to one, it is onto in finite dimension, and
  it is not onto in infinite dimension.
* Annihilators, their dimension, and the match of the subspaces of `V` and of `V*`.
* The dual map, its matrix, its rules, its kernel and its rank, and row rank equals column rank.
* Hyperplanes as kernels of functionals, the Lagrange basis and Lagrange interpolation.

The dual basis of a basis of `F^n` by row reduction, the uniqueness of the trace and the
algorithm for the Lagrange basis are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u

namespace Math3.A2

open Module Submodule LinearMap
open scoped Matrix

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-! ### Functionals and the dual basis -/

/-- A linear functional on `V` is a linear map `φ : V → F`.

In Lean: a functional is a term of `V →ₗ[F] F`. -/
@[book "def:dual-functional"]
abbrev DualFunctional (F V : Type*) [Field F] [AddCommGroup V] [Module F V] : Type _ :=
  V →ₗ[F] F

/-- A functional is linear. -/
theorem dual_functional (φ : Dual F V) (a b : F) (u v : V) :
    φ (a • u + b • v) = a * φ u + b * φ v := by
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The dual space of `V` is the space `V* = Hom(V, F)` of the linear functionals on `V`.

In Lean: the dual space is `Module.Dual F V`. -/
@[book "def:dual-space"]
abbrev DualSpace (F V : Type*) [Field F] [AddCommGroup V] [Module F V] : Type _ :=
  Dual F V

/-- The terms of the dual space are the functionals. -/
theorem dual_space : DualSpace F V = DualFunctional F V :=
  rfl

/-- Let `b_1, ..., b_n` be a basis of `V`. The dual basis is the list of functionals
`φ_1, ..., φ_n` with `φ_i(b_j) = δ_ij`.

In Lean: the dual basis is `b.dualBasis`; `dual_basis_delta` gives `φ_i(b_j) = δ_ij`. -/
@[book "def:dual-basis"]
noncomputable abbrev dualBasisOf {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι F V) :
    Basis ι F (Dual F V) :=
  b.dualBasis

/-- The dual basis has `φ_i(b_j) = δ_ij`. -/
theorem dual_basis_delta {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι F V) (i j : ι) :
    b.dualBasis i (b j) = if j = i then 1 else 0 :=
  b.dualBasis_apply_self i j

/-- Let `b_1, ..., b_n` be a basis of `V`, with dual basis `φ_1, ..., φ_n`. Then the `φ_i` form
a basis of `V*`, and `φ = ∑ φ(b_i) φ_i` and `v = ∑ φ_i(v) b_i`. In particular
`dim V* = dim V`.

In Lean: `b.dualBasis` is a basis by its type; the theorem gives the two expansions and the
dimension. -/
@[book "thm:dual-basis"]
theorem dual_basis_expansions {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι F V)
    (φ : Dual F V) (v : V) :
    φ = ∑ i, φ (b i) • b.dualBasis i ∧ v = ∑ i, b.dualBasis i v • b i ∧
      finrank F (Dual F V) = finrank F V := by
  refine ⟨?_, ?_, (finrank_eq_card_basis b.dualBasis).trans (finrank_eq_card_basis b).symm⟩
  · have := b.dualBasis.sum_repr φ
    simp only [Basis.dualBasis_repr] at this
    exact this.symm
  · have := b.sum_repr v
    simp only [← Basis.dualBasis_apply] at this
    exact this.symm

/-! ### The double dual -/

/-- For `v` in `V`, `ev_v : V* → F` is `ev_v(φ) = φ(v)`. The map `E : V → V**`,
`E(v) = ev_v`, is the evaluation map of `V`.

In Lean: the evaluation map is `Module.Dual.eval F V`. -/
@[book "def:dual-evaluation-map"]
abbrev dualEval (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    V →ₗ[F] Dual F (Dual F V) :=
  Dual.eval F V

/-- The evaluation map sends `v` to `φ ↦ φ v`. -/
theorem dual_evaluation_map (v : V) (φ : Dual F V) : Dual.eval F V v φ = φ v :=
  rfl

/-- For every vector space `V`, the evaluation map `E : V → V**` is one to one. Equivalently,
for each `v ≠ 0` there is a functional `φ` with `φ(v) ≠ 0`. -/
@[book "prop:dual-evaluation-injective"]
theorem dual_evaluation_injective :
    Function.Injective (Dual.eval F V) ∧ ∀ v : V, v ≠ 0 → ∃ φ : Dual F V, φ v ≠ 0 := by
  refine ⟨Module.eval_apply_injective F, fun v hv => ?_⟩
  by_contra h
  exact hv ((Module.forall_dual_apply_eq_zero_iff F v).1 fun φ => by_contra fun hφ => h ⟨φ, hφ⟩)

/-- If `V` is finite-dimensional, the evaluation map `E : V → V**` is an isomorphism. -/
@[book "thm:dual-double-dual"]
theorem dual_double_dual [FiniteDimensional F V] : Function.Bijective (Dual.eval F V) :=
  Module.bijective_dual_eval F V

/-- If `V` is infinite-dimensional, the evaluation map `E : V → V**` is not onto.

In Lean: `F` and `V` are in the same universe. -/
@[book "prop:dual-double-dual-infinite"]
theorem dual_double_dual_infinite {K U : Type u} [Field K] [AddCommGroup U] [Module K U]
    (h : ¬FiniteDimensional K U) : ¬Function.Surjective (Dual.eval K U) := by
  intro hs
  have h0 : Cardinal.aleph0 ≤ Module.rank K U :=
    not_lt.1 fun h' => h (Module.rank_lt_aleph0_iff.1 h')
  let e := LinearEquiv.ofBijective (Dual.eval K U) ⟨Module.eval_apply_injective K, hs⟩
  have h1 := rank_lt_rank_dual h0
  have h2 := rank_lt_rank_dual (h0.trans h1.le)
  rw [← e.rank_eq] at h2
  exact (h1.trans h2).false

/-! ### Annihilators -/

/-- Let `W` be a subspace of `V`. The annihilator of `W` is the set `W⁰` of the functionals
that are zero on `W`.

In Lean: the annihilator is `W.dualAnnihilator`. -/
@[book "def:dual-annihilator"]
abbrev dualAnn (U : Submodule F V) : Submodule F (Dual F V) :=
  U.dualAnnihilator

/-- The annihilator is the set of the functionals that are zero on `U`. -/
theorem dual_annihilator (U : Submodule F V) (φ : Dual F V) :
    φ ∈ U.dualAnnihilator ↔ ∀ w ∈ U, φ w = 0 :=
  U.mem_dualAnnihilator φ

/-- Let `W` be a subspace of `V`, and let `q : V → V/W` be the quotient map. Then `ψ ↦ ψ ∘ q`
is an isomorphism `(V/W)* ≅ W⁰`. -/
@[book "thm:dual-annihilator-dimension"]
theorem dual_quotient_annihilator (U : Submodule F V) :
    ∃ e : Dual F (V ⧸ U) ≃ₗ[F] U.dualAnnihilator,
      ∀ ψ v, (e ψ : Dual F V) v = ψ (Submodule.Quotient.mk v) :=
  ⟨U.dualQuotEquivDualAnnihilator, U.dualQuotEquivDualAnnihilator_apply⟩

/-- If `V` is finite-dimensional, then `dim W + dim W⁰ = dim V`. -/
@[book "thm:dual-annihilator-dimension"]
theorem dual_annihilator_dimension [FiniteDimensional F V] (U : Submodule F V) :
    finrank F U + finrank F U.dualAnnihilator = finrank F V :=
  Subspace.finrank_add_finrank_dualAnnihilator_eq U

/-- Let `V` have dimension `n`. Then `W ↦ W⁰` is a one to one match of the subspaces of `V`
with the subspaces of `V*`. Its inverse is `U ↦ Z(U)`. It reverses inclusion, it sends dimension
`k` to dimension `n - k`, and `(W₁ + W₂)⁰ = W₁⁰ ∩ W₂⁰` and `(W₁ ∩ W₂)⁰ = W₁⁰ + W₂⁰`.

In Lean: `Z(U)` is `U.dualCoannihilator`. -/
@[book "prop:dual-annihilator-match"]
theorem dual_annihilator_match [FiniteDimensional F V] :
    (∀ U : Submodule F V, U.dualAnnihilator.dualCoannihilator = U) ∧
    (∀ S : Submodule F (Dual F V), S.dualCoannihilator.dualAnnihilator = S) ∧
    (∀ U₁ U₂ : Submodule F V, U₁ ≤ U₂ → U₂.dualAnnihilator ≤ U₁.dualAnnihilator) ∧
    (∀ U : Submodule F V, finrank F U.dualAnnihilator = finrank F V - finrank F U) ∧
    (∀ U₁ U₂ : Submodule F V,
      (U₁ ⊔ U₂).dualAnnihilator = U₁.dualAnnihilator ⊓ U₂.dualAnnihilator) ∧
    ∀ U₁ U₂ : Submodule F V,
      (U₁ ⊓ U₂).dualAnnihilator = U₁.dualAnnihilator ⊔ U₂.dualAnnihilator := by
  refine ⟨fun U => Subspace.dualAnnihilator_dualCoannihilator_eq,
    fun S => Subspace.dualCoannihilator_dualAnnihilator_eq, fun _ _ h => dualAnnihilator_anti h,
    fun U => ?_, dualAnnihilator_sup_eq, Subspace.dualAnnihilator_inf_eq⟩
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  omega

/-! ### The dual map -/

/-- Let `T : V → W` be linear. The dual map of `T` is `T' : W* → V*`, `T'(ψ) = ψ ∘ T`.

In Lean: the dual map is `T.dualMap`. -/
@[book "def:dual-map"]
abbrev dualMapOf (T : V →ₗ[F] W) : Dual F W →ₗ[F] Dual F V :=
  T.dualMap

/-- The dual map sends `ψ` to `ψ ∘ T`. -/
theorem dual_map (T : V →ₗ[F] W) (ψ : Dual F W) (v : V) : T.dualMap ψ v = ψ (T v) :=
  rfl

/-- Let `A` be the matrix of `T` in the bases `b` of `V` and `c` of `W`. Then the matrix of `T'`
in the dual bases is `Aᵀ`. -/
@[book "thm:dual-map-matrix"]
theorem dual_map_matrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Basis ι F V) (c : Basis κ F W) (T : V →ₗ[F] W) :
    toMatrix c.dualBasis b.dualBasis T.dualMap = (toMatrix b c T)ᵀ := by
  rw [dualMap_def, toMatrix_transpose]

/-- Let `T : U → V` and `S : V → W` be linear. Then `(S T)' = T' S'` and `I_V' = I_{V*}`. If `T`
is an isomorphism, so is `T'`, and `(T⁻¹)' = (T')⁻¹`.

In Lean: for an isomorphism `e`, the dual map is the isomorphism `e.dualMap`. -/
@[book "prop:dual-map-rules"]
theorem dual_map_rules {U : Type*} [AddCommGroup U] [Module F U] (T : U →ₗ[F] V)
    (S : V →ₗ[F] W) (e : V ≃ₗ[F] W) :
    (S ∘ₗ T).dualMap = T.dualMap ∘ₗ S.dualMap ∧ (LinearMap.id : V →ₗ[F] V).dualMap = .id ∧
      (e.dualMap : Dual F W →ₗ[F] Dual F V) = (e : V →ₗ[F] W).dualMap ∧
      e.symm.dualMap = e.dualMap.symm :=
  ⟨rfl, dualMap_id, rfl, rfl⟩

/-- For every linear map `T : V → W`, of any dimension, `ker T' = (im T)⁰`. -/
@[book "prop:dual-map-kernel"]
theorem dual_map_kernel (T : V →ₗ[F] W) : ker T.dualMap = (range T).dualAnnihilator :=
  ker_dualMap_eq_dualAnnihilator_range T

/-- Let `V` and `W` be finite-dimensional, and let `T : V → W` be linear. Then
`im T' = (ker T)⁰` and `rank T' = rank T`. -/
@[book "thm:dual-map-rank"]
theorem dual_map_rank [FiniteDimensional F V] [FiniteDimensional F W] (T : V →ₗ[F] W) :
    range T.dualMap = (ker T).dualAnnihilator ∧
      finrank F (range T.dualMap) = finrank F (range T) :=
  ⟨range_dualMap_eq_dualAnnihilator_ker T, finrank_range_dualMap_eq_finrank_range T⟩

/-- For each matrix `A` over a field, the row space and the column space have the same
dimension.

In Lean: the rows of `A` are the vectors `A i`, and its columns are the rows of `Aᵀ`. -/
@[book "cor:dual-row-rank"]
theorem dual_row_rank {m n : Type*} [Finite m] [Finite n] (A : Matrix m n F) :
    finrank F (span F (Set.range A)) = finrank F (span F (Set.range Aᵀ)) := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  exact A.rank_eq_finrank_span_row.symm.trans A.rank_eq_finrank_span_cols

/-! ### Hyperplanes and interpolation -/

/-- Let `H` be a subspace of `V`. Then `H` is the kernel of a nonzero functional exactly when
`H` has codimension 1.

In Lean: the codimension is `finrank F (V ⧸ H)`.

Partial: The second sentence, on two functionals with the same kernel, is left out. -/
@[book "prop:dual-hyperplane"]
theorem dual_hyperplane (H : Submodule F V) :
    (∃ φ : Dual F V, φ ≠ 0 ∧ ker φ = H) ↔ finrank F (V ⧸ H) = 1 := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have htop : range φ = ⊤ := by
      rcases Ideal.eq_bot_or_top (range φ) with h | h
      · exact absurd (range_eq_bot.1 h) hφ
      · exact h
    rw [φ.quotKerEquivRange.finrank_eq, htop, finrank_top, finrank_self]
  · intro h
    have : FiniteDimensional F (V ⧸ H) := Module.finite_of_finrank_eq_succ h
    let e : (V ⧸ H) ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ (by rw [h, finrank_self])
    refine ⟨e.toLinearMap ∘ₗ H.mkQ, fun h0 => ?_, ?_⟩
    · have : Nontrivial (V ⧸ H) := Module.nontrivial_of_finrank_eq_succ h
      obtain ⟨x, hx⟩ := exists_ne (0 : V ⧸ H)
      obtain ⟨v, rfl⟩ := H.mkQ_surjective x
      exact hx (e.map_eq_zero_iff.1 (LinearMap.congr_fun h0 v))
    · rw [LinearEquiv.ker_comp, ker_mkQ]

open Polynomial Finset in
/-- The polynomials `l_0, ..., l_n` form the Lagrange basis of `P_n` for the nodes
`t_0, ..., t_n`.

In Lean: `l_i` is `Lagrange.basis univ t i`; `dual_lagrange_basis` gives `l_i(t_j) = δ_ij`, so
the evaluations at the nodes are the dual basis. -/
@[book "def:dual-lagrange-basis"]
noncomputable abbrev dualLagrange {n : ℕ} (t : Fin (n + 1) → F) (i : Fin (n + 1)) : F[X] :=
  Lagrange.basis univ t i

open Polynomial Finset in
/-- The Lagrange polynomials have `l_i(t_j) = δ_ij`. -/
theorem dual_lagrange_basis {n : ℕ} {t : Fin (n + 1) → F} (ht : Function.Injective t)
    (i j : Fin (n + 1)) : (Lagrange.basis univ t i).eval (t j) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self ht.injOn (mem_univ i)
  · exact Lagrange.eval_basis_of_ne h (mem_univ j)

open Polynomial Finset in
/-- Let `t_0, ..., t_n` be distinct elements of `F`. For every `p` in `P_n`,
`p = ∑ p(t_i) l_i`.

In Lean: the sum is `Lagrange.interpolate`.

Partial: That the evaluations form the dual basis, and the expansion of a functional, are left
out. -/
@[book "prop:dual-lagrange"]
theorem dual_lagrange {n : ℕ} {t : Fin (n + 1) → F} (ht : Function.Injective t) {p : F[X]}
    (hp : p.degree ≤ n) : p = Lagrange.interpolate univ t (fun i => p.eval (t i)) := by
  refine Lagrange.eq_interpolate ht.injOn (hp.trans_lt ?_)
  rw [card_univ, Fintype.card_fin]
  exact_mod_cast Nat.lt_succ_self n

end Math3.A2
