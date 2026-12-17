/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.AdjoinRoot
import Math3.Core

/-!
# A2 Chapter 2: quotient spaces

This module states and proves the results of Chapter 2 of the volume A2.

* Cosets of a subspace, equal cosets, and the operations on cosets.
* The quotient space and the quotient map, a basis and the dimension of a quotient.
* Maps out of a quotient and the three isomorphism theorems, and the subspaces of a quotient.
* Codimension, and the polynomials modulo a polynomial `p`.
* Exact sequences, the splitting of a short exact sequence, and the dimensions in it.

The normal form modulo a subspace, which needs the reduced row echelon form, is not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A2

open Module Submodule LinearMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-! ### Cosets -/

/-- For `v` in `V`, the coset of `W` through `v` is the set `v + W = {v + w : w ∈ W}`. -/
@[book "def:quo-coset"]
def quoCoset (W : Submodule F V) (v : V) : Set V :=
  {u | ∃ w ∈ W, u = v + w}

theorem mem_quoCoset {W : Submodule F V} {v x : V} : x ∈ quoCoset W v ↔ x - v ∈ W := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨x - v, h, (add_sub_cancel v x).symm⟩

theorem quoCoset_eq_iff {W : Submodule F V} {u v : V} :
    quoCoset W u = quoCoset W v ↔ u - v ∈ W := by
  constructor
  · intro h
    have hu : u ∈ quoCoset W u := mem_quoCoset.2 (by simp)
    rw [h] at hu
    exact mem_quoCoset.1 hu
  · intro h
    ext x
    rw [mem_quoCoset, mem_quoCoset]
    constructor
    · intro hx
      have e : x - v = (x - u) + (u - v) := by abel
      rw [e]
      exact add_mem hx h
    · intro hx
      have e : x - u = (x - v) - (u - v) := by abel
      rw [e]
      exact sub_mem hx h

/-- For `u` and `v` in `V` the following are equivalent: `u + W = v + W`; `u` lies in `v + W`;
`u - v` lies in `W`. Two cosets are either equal or disjoint, and the cosets of `W` cover `V`. -/
@[book "prop:quo-coset-equal"]
theorem quo_coset_equal (W : Submodule F V) (u v : V) :
    (quoCoset W u = quoCoset W v ↔ u ∈ quoCoset W v) ∧ (u ∈ quoCoset W v ↔ u - v ∈ W) ∧
      (quoCoset W u = quoCoset W v ∨ Disjoint (quoCoset W u) (quoCoset W v)) ∧
      u ∈ quoCoset W u := by
  refine ⟨by rw [quoCoset_eq_iff, mem_quoCoset], mem_quoCoset, ?_, mem_quoCoset.2 (by simp)⟩
  by_cases h : u - v ∈ W
  · exact Or.inl (quoCoset_eq_iff.2 h)
  · refine Or.inr (Set.disjoint_left.2 fun x hu hv => h ?_)
    have e : u - v = (x - v) - (x - u) := by abel
    rw [e]
    exact sub_mem (mem_quoCoset.1 hv) (mem_quoCoset.1 hu)

/-- If `u + W = u' + W` and `v + W = v' + W`, then `(u + v) + W = (u' + v') + W` and
`cu + W = cu' + W` for each scalar `c`. -/
@[book "prop:quo-well-defined"]
theorem quo_well_defined (W : Submodule F V) {u u' v v' : V}
    (hu : quoCoset W u = quoCoset W u') (hv : quoCoset W v = quoCoset W v') (c : F) :
    quoCoset W (u + v) = quoCoset W (u' + v') ∧ quoCoset W (c • u) = quoCoset W (c • u') := by
  rw [quoCoset_eq_iff] at hu hv ⊢
  rw [quoCoset_eq_iff, ← smul_sub]
  refine ⟨?_, W.smul_mem c hu⟩
  have e : u + v - (u' + v') = (u - u') + (v - v') := by abel
  rw [e]
  exact add_mem hu hv

/-! ### The quotient space -/

/-- The set of the cosets of `W` in `V`, with the operations on cosets, is the quotient space
`V/W`.

In Lean: the quotient space is `V ⧸ W`, with the class `Submodule.Quotient.mk v` of `v`. By
`quo_quotient_space`, two classes are equal when the cosets are equal, and the operations are
those on cosets. -/
@[book "def:quo-quotient-space"]
abbrev QuoSpace (W : Submodule F V) : Type _ :=
  V ⧸ W

/-- Two classes in `V ⧸ W` are equal when the cosets are equal, and the operations are those on
cosets. -/
theorem quo_quotient_space (W : Submodule F V) (u v : V) (c : F) :
    ((Submodule.Quotient.mk u : V ⧸ W) = Submodule.Quotient.mk v ↔ quoCoset W u = quoCoset W v) ∧
      (Submodule.Quotient.mk u + Submodule.Quotient.mk v : V ⧸ W) = Submodule.Quotient.mk (u + v) ∧
      (c • Submodule.Quotient.mk u : V ⧸ W) = Submodule.Quotient.mk (c • u) := by
  refine ⟨by rw [Submodule.Quotient.eq, quoCoset_eq_iff], rfl, rfl⟩

/-- The quotient map `q : V → V/W` sends `v` to `v + W`.

In Lean: the quotient map is `W.mkQ`. By `quo_quotient_map`, it is onto, and its kernel is
`W`. -/
@[book "def:quo-quotient-map"]
abbrev quoMap (W : Submodule F V) : V →ₗ[F] V ⧸ W :=
  W.mkQ

/-- The quotient map sends `v` to its class, it is onto, and its kernel is `W`. -/
theorem quo_quotient_map (W : Submodule F V) :
    (∀ v, W.mkQ v = Submodule.Quotient.mk v) ∧ Function.Surjective W.mkQ ∧ ker W.mkQ = W :=
  ⟨fun _ => rfl, W.mkQ_surjective, W.ker_mkQ⟩

/-- Let `(w_j)` be a basis of `W`, and extend it to a basis `(w_j) ∪ (v_k)` of `V`. Then the
cosets `(v_k + W)` form a basis of `V/W`.

In Lean: the vectors `v_k` are a basis of a complement `C` of `W`. -/
@[book "thm:quo-dimension"]
theorem quo_dimension_basis {W C : Submodule F V} (h : IsCompl W C) {κ : Type*}
    (b : Basis κ F C) : ∃ b' : Basis κ F (V ⧸ W), ∀ k, b' k = W.mkQ (b k) :=
  ⟨b.map (quotientEquivOfIsCompl W C h).symm, fun k => by
    rw [Basis.map_apply, LinearEquiv.symm_apply_eq]
    exact (quotientEquivOfIsCompl_apply_mk_right h (b k)).symm⟩

/-- If `V` is finite-dimensional, then `dim V/W = dim V - dim W`. -/
@[book "thm:quo-dimension"]
theorem quo_dimension [FiniteDimensional F V] (W : Submodule F V) :
    finrank F (V ⧸ W) = finrank F V - finrank F W := by
  have := W.finrank_quotient_add_finrank
  omega

/-! ### The isomorphism theorems -/

/-- Let `W` be a subspace of `V`, and let `T : V → U` be a linear map with `W ⊆ ker T`. Then
there is exactly one linear map `T̄ : V/W → U` with `T̄ ∘ q = T`. -/
@[book "thm:quo-universal"]
theorem quo_universal {U : Type*} [AddCommGroup U] [Module F U] (W : Submodule F V)
    (T : V →ₗ[F] U) (h : W ≤ ker T) : ∃! T' : (V ⧸ W) →ₗ[F] U, T' ∘ₗ W.mkQ = T :=
  ⟨W.liftQ T h, W.liftQ_mkQ T h,
    fun _ hT => linearMap_qext _ (hT.trans (W.liftQ_mkQ T h).symm)⟩

/-- Let `T : V → U` be linear. Then `T̄(v + ker T) = T(v)` is an isomorphism
`V / ker T ≅ im T`. -/
@[book "thm:quo-first-isomorphism"]
theorem quo_first_isomorphism {U : Type*} [AddCommGroup U] [Module F U] (T : V →ₗ[F] U) :
    ∃ e : (V ⧸ ker T) ≃ₗ[F] range T, ∀ v, (e (Submodule.Quotient.mk v) : U) = T v :=
  ⟨T.quotKerEquivRange, T.quotKerEquivRange_apply_mk⟩

/-- Let `U` and `W` be subspaces of `V`. Then `u + (U ∩ W) ↦ u + W` is an isomorphism
`U / (U ∩ W) ≅ (U + W) / W`.

In Lean: `U ∩ W` and `W` are seen as subspaces of `U` and of `U + W` by `comap`. -/
@[book "thm:quo-second-isomorphism"]
theorem quo_second_isomorphism (U W : Submodule F V) :
    ∃ e : (U ⧸ (U ⊓ W).comap U.subtype) ≃ₗ[F] ((U ⊔ W : Submodule F V) ⧸ W.comap (U ⊔ W).subtype),
      ∀ u : U, e (Submodule.Quotient.mk u) = Submodule.Quotient.mk ⟨u, mem_sup_left u.2⟩ :=
  ⟨quotientInfEquivSupQuotient U W, fun u => quotientInfEquivSupQuotient_apply_mk U W u⟩

/-- Let `U ⊆ W` be subspaces of `V`. Then `W/U` is a subspace of `V/U`, and
`(v + U) + W/U ↦ v + W` is an isomorphism `(V/U) / (W/U) ≅ V/W`.

In Lean: `W/U` is the image `W.map U.mkQ`. -/
@[book "thm:quo-third-isomorphism"]
theorem quo_third_isomorphism {U W : Submodule F V} (h : U ≤ W) :
    ∃ e : ((V ⧸ U) ⧸ W.map U.mkQ) ≃ₗ[F] V ⧸ W,
      ∀ v, e (Submodule.Quotient.mk (Submodule.Quotient.mk v)) = Submodule.Quotient.mk v :=
  ⟨quotientQuotientEquivQuotient U W h, fun _ => rfl⟩

/-- Let `U` be a subspace of `V`, with the quotient map `q : V → V/U`. The maps `W ↦ q(W)` and
`S ↦ q⁻¹(S)` are inverse bijections between the subspaces `W` of `V` that contain `U` and the
subspaces `S` of `V/U`. They keep inclusion. -/
@[book "thm:quo-correspondence"]
theorem quo_correspondence (U : Submodule F V) :
    (∀ W, U ≤ W → (W.map U.mkQ).comap U.mkQ = W) ∧
      (∀ S : Submodule F (V ⧸ U), U ≤ S.comap U.mkQ ∧ (S.comap U.mkQ).map U.mkQ = S) ∧
      Monotone (fun W : Submodule F V => W.map U.mkQ) ∧
      Monotone (fun S : Submodule F (V ⧸ U) => S.comap U.mkQ) := by
  refine ⟨fun W h => by rw [comap_map_mkQ, sup_eq_right.2 h], fun S => ⟨?_, ?_⟩,
    fun _ _ h => map_mono h, fun _ _ h => comap_mono h⟩
  · intro x hx
    rw [mem_comap, mkQ_apply, (Submodule.Quotient.mk_eq_zero U).2 hx]
    exact S.zero_mem
  · exact map_comap_eq_of_surjective U.mkQ_surjective S

/-! ### Codimension -/

/-- The codimension of a subspace `W` of `V` is `codim W = dim V/W`. -/
@[book "def:quo-codimension"]
noncomputable def quoCodim (W : Submodule F V) : Cardinal :=
  Module.rank F (V ⧸ W)

/-- In finite dimension, `codim W = dim V - dim W`. -/
theorem quoCodim_eq [FiniteDimensional F V] (W : Submodule F V) :
    quoCodim W = (finrank F V - finrank F W : ℕ) := by
  rw [quoCodim, ← Module.finrank_eq_rank, quo_dimension]

open Polynomial in
/-- The cosets `1 + (p), x + (p), ..., x^(d-1) + (p)` form a basis of `F[x]/(p)`. So
`codim (p) = deg p`.

In Lean: `F[x]/(p)` is `AdjoinRoot p`, and the coset `x + (p)` is `AdjoinRoot.root p`. -/
@[book "prop:quo-polys-mod-p"]
theorem quo_polys_mod_p {p : F[X]} (hp : p ≠ 0) :
    (∃ b : Basis (Fin p.natDegree) F (AdjoinRoot p), ∀ i, b i = AdjoinRoot.root p ^ (i : ℕ)) ∧
      finrank F (AdjoinRoot p) = p.natDegree := by
  refine ⟨⟨(AdjoinRoot.powerBasis hp).basis.reindex (finCongr (AdjoinRoot.powerBasis_dim hp)),
    fun i => ?_⟩, (AdjoinRoot.powerBasis hp).finrank.trans (AdjoinRoot.powerBasis_dim hp)⟩
  simp [Basis.reindex_apply, PowerBasis.coe_basis]

/-! ### Exact sequences -/

/-- A short exact sequence `0 → U → V → W → 0`: `f` is one to one, `im f = ker g`, and `g` is
onto.

In Lean: the exactness `im f = ker g` at `V` is Mathlib's `Function.Exact f g`. -/
@[book "def:quo-exact-sequence"]
def QuoShortExact {U W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
    (f : U →ₗ[F] V) (g : V →ₗ[F] W) : Prop :=
  Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g

/-- The sequence is short exact exactly when `ker f = 0`, `im f = ker g` and `im g = W`. -/
theorem quoShortExact_iff {U W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup W]
    [Module F W] (f : U →ₗ[F] V) (g : V →ₗ[F] W) :
    QuoShortExact f g ↔ ker f = ⊥ ∧ range f = ker g ∧ range g = ⊤ :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨ker_eq_bot.2 h1, (exact_iff.1 h2).symm, range_eq_top.2 h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨ker_eq_bot.1 h1, exact_iff.2 h2.symm, range_eq_top.1 h3⟩⟩

/-- Let `0 → U → V → W → 0` be exact. Then there is a linear map `s : W → V` with
`g ∘ s = id_W`, and `V = f(U) ⊕ s(W)`. In particular `V ≅ U × W`. -/
@[book "prop:quo-split"]
theorem quo_split {U W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
    {f : U →ₗ[F] V} {g : V →ₗ[F] W} (h : QuoShortExact f g) :
    ∃ s : W →ₗ[F] V, g ∘ₗ s = LinearMap.id ∧ IsCompl (range f) (range s) ∧
      Nonempty (V ≃ₗ[F] U × W) := by
  obtain ⟨hf, hfg, hg⟩ := h
  obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective (range_eq_top.2 hg)
  have hs' : ∀ w, g (s w) = w := fun w => LinearMap.congr_fun hs w
  have hc : IsCompl (range f) (range s) := by
    rw [← exact_iff.1 hfg]
    constructor
    · rw [disjoint_def]
      intro x hx hx'
      obtain ⟨w, rfl⟩ := mem_range.1 hx'
      rw [mem_ker, hs'] at hx
      rw [hx, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      rw [← sub_add_cancel v (s (g v))]
      exact add_mem_sup (by rw [mem_ker, map_sub, hs', sub_self]) (mem_range_self s (g v))
  have hsi : Function.Injective s := Function.LeftInverse.injective hs'
  exact ⟨s, hs, hc, ⟨(prodEquivOfIsCompl _ _ hc).symm ≪≫ₗ
    LinearEquiv.prodCongr (LinearEquiv.ofInjective f hf).symm (LinearEquiv.ofInjective s hsi).symm⟩⟩

/-- If `0 → U → V → W → 0` is exact and `V` is finite-dimensional, then
`dim V = dim U + dim W`. -/
@[book "cor:quo-alternating-sum"]
theorem quo_alternating_sum {U W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup W]
    [Module F W] [FiniteDimensional F V] {f : U →ₗ[F] V} {g : V →ₗ[F] W}
    (h : QuoShortExact f g) : finrank F V = finrank F U + finrank F W := by
  obtain ⟨hf, hfg, hg⟩ := h
  have := LinearMap.finrank_range_add_finrank_ker g
  rw [range_eq_top.2 hg, finrank_top, exact_iff.1 hfg, finrank_range_of_inj hf] at this
  omega

end Math3.A2
