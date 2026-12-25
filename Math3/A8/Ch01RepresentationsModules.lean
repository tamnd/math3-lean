/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 1: representations and modules

This file states the chapter on representations and their modules. It covers:

* representations, permutation and regular representations;
* intertwining maps, subrepresentations, kernels and images, irreducible representations;
* representations as modules over the group algebra, abelian groups and the center;
* the dual, the tensor product, and Hom as a tensor product;
* invariant vectors and intertwining maps as invariants;
* linear characters, the abelianization, and the sign and standard representations.

Not stated here: the irreducibility of the representation of $S_3$ on the plane of the triangle.
The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Representation Module

namespace Math3.A8

/-- **Representation.** Let $G$ be a group and $k$ a field. A representation of $G$ over $k$ is a
vector space $V$ over $k$ with a homomorphism $\rho \colon G \to \mathrm{GL}(V)$ into the group of
the invertible linear maps of $V$. The degree of the representation is $\dim V$.

In Lean: Mathlib's `Representation k G V`, a monoid homomorphism from `G` to the linear maps of
`V`. For a group `G` each `ρ g` is invertible, with inverse `ρ g⁻¹`. The degree is
`Module.finrank k V`. -/
@[book "def:rgal-representation"]
abbrev RepresentationBook (k G V : Type*) [CommSemiring k] [Monoid G] [AddCommMonoid V]
    [Module k V] : Type _ :=
  Representation k G V

/-- **Permutation representation.** Let $G$ act on a finite set $X$. The permutation
representation of the action is the space $k^X$ with the basis $e_x$, $x \in X$, and
$\rho(g)e_x = e_{gx}$.

In Lean: Mathlib's `Representation.ofMulAction k G X` on the space `X →₀ k` of finitely
supported functions, with the basis of the functions `Finsupp.single x 1`. -/
@[book "def:rgal-permutation"]
noncomputable abbrev permutationRepBook (k G X : Type*) [CommSemiring k] [Monoid G]
    [MulAction G X] : Representation k G (MonoidAlgebra k X) :=
  Representation.ofMulAction k G X

/-- **Regular representation.** The regular representation of a finite group $G$ is the
permutation representation of the action of $G$ on itself by left multiplication. Its space is
$k[G]$, with the basis $G$, and $\rho_{\mathrm{reg}}(g)$ is the multiplication by $g$ from the
left.

In Lean: `Representation.ofMulAction k G G` on `G →₀ k`, the space of the group algebra. -/
@[book "def:rgal-regular"]
noncomputable abbrev regularRepBook (k G : Type*) [CommSemiring k] [Monoid G] :
    Representation k G (MonoidAlgebra k G) :=
  Representation.ofMulAction k G G

/-- **Intertwining map.** Let $(V, \rho)$ and $(W, \sigma)$ be representations of $G$ over $k$. An
intertwining map is a linear map $f \colon V \to W$ with $f\rho(g) = \sigma(g)f$ for all
$g \in G$. They form a subspace $\operatorname{Hom}_G(V, W)$ of $\operatorname{Hom}(V, W)$. If an
intertwining map is bijective, then $V$ and $W$ are equivalent representations.

In Lean: Mathlib's `Representation.IntertwiningMap ρ σ`, a linear map with
`f ∘ₗ ρ g = σ g ∘ₗ f`. These maps form a module over `k`. An equivalence is
`Representation.Equiv ρ σ`. -/
@[book "def:rgal-intertwining"]
abbrev IntertwiningBook {k G V W : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V]
    [Module k V] [AddCommMonoid W] [Module k W] (ρ : Representation k G V)
    (σ : Representation k G W) : Type _ :=
  Representation.IntertwiningMap ρ σ

/-- **Subrepresentation.** A subrepresentation of $(V, \rho)$ is a subspace $U$ with
$\rho(g)U \subseteq U$ for all $g \in G$.

In Lean: Mathlib's `Subrepresentation ρ`, a submodule of `V` that each `ρ g` maps into itself. -/
@[book "def:rgal-subrepresentation"]
abbrev SubrepresentationBook {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V]
    [Module k V] (ρ : Representation k G V) : Type _ :=
  Subrepresentation ρ

/-- **Kernel and image.** Let $f \colon V \to W$ be an intertwining map. Then $\ker f$ is a
subrepresentation of $V$ and $\operatorname{im} f$ is a subrepresentation of $W$. If $f$ is
bijective, then $f^{-1}$ is an intertwining map.

In Lean: Mathlib's subrepresentations `f.ker` and `f.range` have the kernel and the image as
their elements, and the inverse of a bijective `f` commutes with the actions. -/
@[book "prop:rgal-kernel-image"]
theorem rgal_kernel_image {k G V W : Type*} [CommRing k] [Monoid G] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} (f : IntertwiningMap ρ σ) :
    (∀ v, v ∈ f.ker ↔ f v = 0) ∧ (∀ w, w ∈ f.range ↔ ∃ v, f v = w) ∧
      ∀ hf : Function.Bijective f, ∀ (g : G) (w : W),
        (Equiv.ofBijective f hf).symm (σ g w) = ρ g ((Equiv.ofBijective f hf).symm w) := by
  refine ⟨fun v => Iff.rfl, fun w => Iff.rfl, fun hf g w => ?_⟩
  apply hf.1
  rw [Equiv.ofBijective_apply_symm_apply (⇑f) hf, f.isIntertwining,
    Equiv.ofBijective_apply_symm_apply (⇑f) hf]

/-- **Irreducible representation.** A representation $V$ is an irreducible representation if
$V \ne 0$ and its only subrepresentations are $0$ and $V$.

In Lean: Mathlib's `Representation.IsIrreducible ρ`, which says that the lattice of the
subrepresentations has exactly two elements, `⊥` and `⊤`. -/
@[book "def:rgal-irreducible"]
abbrev IsIrreducibleBook {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : Prop :=
  Representation.IsIrreducible ρ

open scoped MonoidAlgebra in
/-- **Representations and modules.** Let $G$ be a finite group and $k$ a field.
1. A representation $(V, \rho)$ of $G$ over $k$ is the same as a left $k[G]$-module $V$, with
$\bigl(\sum_g a_g g\bigr)v = \sum_g a_g \rho(g)v$.
2. The intertwining maps $V \to W$ are the homomorphisms of $k[G]$-modules, and equivalent
representations are isomorphic modules.
3. The subrepresentations of $V$ are the submodules, and the irreducible representations are the
simple modules.
4. The regular representation is the module $k[G]$ itself.

In Lean: `ρ.asModule` is `V` as a `k[G]`-module, on which `g` acts by `ρ g`; Mathlib's
`equivLinearMapAsModule`, `subrepresentationSubmoduleOrderIso`,
`irreducible_iff_isSimpleModule_asModule` and `ofMulActionSelfAsModuleEquiv` give the rest.

Partial: The action is given on the elements `g` of `G`, which span `k[G]`. The statement that
equivalent representations are isomorphic modules is left out. -/
@[book "thm:rgal-modules"]
theorem rgal_modules {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W) :
    (∀ (g : G) (v : V),
      ρ.asModuleEquiv.symm (ρ g v) = MonoidAlgebra.of k G g • ρ.asModuleEquiv.symm v) ∧
    Nonempty (IntertwiningMap ρ σ ≃ₗ[k] (ρ.asModule →ₗ[k[G]] σ.asModule)) ∧
    Nonempty (Subrepresentation ρ ≃o Submodule k[G] ρ.asModule) ∧
    (ρ.IsIrreducible ↔ IsSimpleModule k[G] ρ.asModule) ∧
    Nonempty ((Representation.ofMulAction k G G).asModule ≃ₗ[k[G]] k[G]) :=
  ⟨fun g v => ρ.asModuleEquiv_symm_map_rho g v,
    ⟨IntertwiningMap.equivLinearMapAsModule ρ σ⟩,
    ⟨Subrepresentation.subrepresentationSubmoduleOrderIso⟩,
    ρ.irreducible_iff_isSimpleModule_asModule,
    ⟨Representation.ofMulActionSelfAsModuleEquiv⟩⟩

/-- **Abelian groups.** Let $G$ be a finite abelian group. Every irreducible representation of $G$
over $\mathbb{C}$ has degree $1$.

In Lean: Mathlib's `IsIrreducible.finrank_eq_one_of_isMulCommutative`. A finite group makes an
irreducible representation finite dimensional. -/
@[book "thm:rgal-abelian-degree-one"]
theorem rgal_abelian_degree_one {G V : Type*} [CommGroup G] [Finite G] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible] : Module.finrank ℂ V = 1 := by
  have : FiniteDimensional ℂ V := ρ.asModuleEquiv.finiteDimensional
  exact IsIrreducible.finrank_eq_one_of_isMulCommutative ρ

/-- **The center acts by scalars.** Let $V$ be an irreducible representation of $G$ over
$\mathbb{C}$. Each element $z$ of the center $Z(G)$ acts on $V$ as a scalar.

In Lean: for a finite group `G`, the map `ρ z` is an intertwining map from `ρ` to itself, and
Schur's lemma, Mathlib's `algebraMap_intertwiningMap_bijective_of_isAlgClosed`, makes it a
scalar. -/
@[book "cor:rgal-center-scalar"]
theorem rgal_center_scalar {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] {z : G} (hz : z ∈ Subgroup.center G) :
    ∃ c : ℂ, ρ z = c • LinearMap.id := by
  have : FiniteDimensional ℂ V := ρ.asModuleEquiv.finiteDimensional
  let f : IntertwiningMap ρ ρ :=
    { toLinearMap := ρ z
      isIntertwining' := fun g => by
        change ρ z * ρ g = ρ g * ρ z
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz g] }
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 f
  refine ⟨c, LinearMap.ext fun v => ?_⟩
  have h := congrArg (fun φ : IntertwiningMap ρ ρ => φ v) hc
  simp only [IntertwiningMap.algebraMap_apply] at h
  have h2 : (ρ z) v = (c • (1 : IntertwiningMap ρ ρ)) v := h.symm
  rw [LinearMap.smul_apply, LinearMap.id_apply, h2]
  rfl

/-- **Dual representation.** The dual representation of $V$ is the dual space
$V^{*} = \operatorname{Hom}(V, k)$ with $(\rho^{*}(g)\alpha)(v) = \alpha(\rho(g^{-1})v)$.

In Lean: Mathlib's `Representation.dual ρ`, with `dual ρ g` the transpose of `ρ g⁻¹`. -/
@[book "def:rgal-dual"]
abbrev dualBook {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
    (ρ : Representation k G V) : Representation k G (Module.Dual k V) :=
  Representation.dual ρ

/-- **Tensor product of representations.** The tensor product of representations $V$ and $W$ is
$V \otimes W$ with $g(v \otimes w) = \rho(g)v \otimes \sigma(g)w$. In bases, the matrix of $g$ is
the Kronecker product $\rho(g) \otimes \sigma(g)$.

In Lean: Mathlib's `Representation.tprod ρ σ`, with `(ρ ⊗ σ) g = TensorProduct.map (ρ g) (σ g)`.
-/
@[book "def:rgal-tensor"]
noncomputable abbrev tensorBook {k G V W : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V]
    [Module k V] [AddCommMonoid W] [Module k W] (ρ : Representation k G V)
    (σ : Representation k G W) : Representation k G (TensorProduct k V W) :=
  Representation.tprod ρ σ

/-- **Hom as a tensor product.** The map $\Phi \colon V^{*} \otimes W \to \operatorname{Hom}(V, W)$
with $\Phi(\alpha \otimes w)(v) = \alpha(v)w$ is an equivalence of representations.

In Lean: for `V` of finite dimension, Mathlib's `dualTensorHom k V W` has this formula, it is
bijective, and `dualTensorHom_comm` says that it commutes with the actions. -/
@[book "prop:rgal-dual-tensor-hom"]
theorem rgal_dual_tensor_hom {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] (ρ : Representation k G V)
    (σ : Representation k G W) :
    (∀ (α : Module.Dual k V) (w : W) (v : V), dualTensorHom k V W (α ⊗ₜ w) v = α v • w) ∧
    Function.Bijective (dualTensorHom k V W) ∧
    ∀ g : G, dualTensorHom k V W ∘ₗ (ρ.dual.tprod σ) g = (linHom ρ σ) g ∘ₗ dualTensorHom k V W :=
  ⟨fun _ _ _ => rfl, dualTensorHom_bijective, fun g => by
    rw [tprod_apply]; exact dualTensorHom_comm ρ σ g⟩

/-- **Invariant vectors.** The invariant vectors of a representation $V$ are the vectors of
$V^G = \{v \in V : \rho(g)v = v \text{ for all } g \in G\}$.

In Lean: Mathlib's `Representation.invariants ρ`, a submodule of `V`. -/
@[book "def:rgal-invariants"]
noncomputable abbrev invariantsBook {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) : Submodule k V :=
  Representation.invariants ρ

/-- **Intertwining maps are invariants.** For representations $V$ and $W$ of $G$,
$\operatorname{Hom}_G(V, W) = \operatorname{Hom}(V, W)^G$. So
$\operatorname{Hom}_G(V, W) \cong (V^{*} \otimes W)^G$.

In Lean: a linear map is invariant under `linHom ρ σ` exactly when it is an intertwining map;
Mathlib's `invariantsEquivIntertwiningMap` is the identification. For `V` of finite dimension,
`dualTensorHom` carries the invariants of `V^* ⊗ W` onto those of `Hom(V, W)`. -/
@[book "thm:rgal-hom-invariants"]
theorem rgal_hom_invariants {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W) :
    (∀ f : V →ₗ[k] W,
      f ∈ (linHom ρ σ).invariants ↔ ∀ (g : G) (v : V), f (ρ g v) = σ g (f v)) ∧
    Nonempty ((linHom ρ σ).invariants ≃ₗ[k] IntertwiningMap ρ σ) ∧
    (FiniteDimensional k V →
      Nonempty (IntertwiningMap ρ σ ≃ₗ[k] (ρ.dual.tprod σ).invariants)) := by
  refine ⟨fun f => ?_, ⟨invariantsEquivIntertwiningMap ρ σ⟩, fun _ => ?_⟩
  · rw [mem_invariants]
    constructor
    · intro h g v
      have := congrArg (fun φ : V →ₗ[k] W => φ (ρ g v)) (h g)
      simpa [linHom_apply] using this.symm
    · intro h g
      ext v
      simp [linHom_apply, h]
  · let e := dualTensorHomEquiv k V W
    have hmap : (ρ.dual.tprod σ).invariants.map (e : _ →ₗ[k] _) = (linHom ρ σ).invariants := by
      ext f
      rw [Submodule.mem_map_equiv, mem_invariants, mem_invariants]
      refine forall_congr' fun g => ?_
      have hc : ∀ x, e ((ρ.dual.tprod σ) g x) = (linHom ρ σ) g (e x) := fun x => by
        rw [tprod_apply]
        exact congrArg (fun φ : _ →ₗ[k] _ => φ x) (dualTensorHom_comm ρ σ g)
      constructor
      · intro h
        have h' := hc (e.symm f)
        rw [h, e.apply_symm_apply] at h'
        exact h'.symm
      · intro h
        apply e.injective
        rw [hc, e.apply_symm_apply, h]
    exact ⟨(invariantsEquivIntertwiningMap ρ σ).symm.trans
      ((LinearEquiv.ofEq _ _ hmap).symm.trans (e.submoduleMap _).symm)⟩

/-- **Linear character.** A linear character of $G$ over $k$ is a homomorphism
$\chi \colon G \to k^{\times}$, that is, a representation of degree $1$.

In Lean: the monoid homomorphisms `G →* kˣ`. -/
@[book "def:rgal-linear-character"]
abbrev LinearCharacterBook (k G : Type*) [Monoid k] [Monoid G] : Type _ :=
  G →* kˣ

/-- **Linear characters and the abelianization.** Every linear character $\chi$ of $G$ has
$G' \subseteq \ker \chi$. The map $\bar\chi \mapsto \bar\chi \circ \pi$, with
$\pi \colon G \to G/G'$ the quotient map, is a bijection from the linear characters of $G/G'$ to
those of $G$.

In Lean: Mathlib's `Group.Abelianization G` is the quotient of `G` by `commutator G`, and
`Group.Abelianization.lift` is the bijection. -/
@[book "prop:rgal-linear-abelianization"]
theorem rgal_linear_abelianization (k G : Type*) [Field k] [Group G] :
    (∀ χ : G →* kˣ, commutator G ≤ χ.ker) ∧
    Function.Bijective
      (fun χ : Group.Abelianization G →* kˣ => χ.comp Group.Abelianization.of) :=
  ⟨fun χ => Group.Abelianization.commutator_le_ker χ, Group.Abelianization.lift.symm.bijective⟩

/-- The sign of a permutation as a unit of `k`. -/
def signUnitsBook (k : Type*) [Field k] (n : ℕ) : Equiv.Perm (Fin n) →* kˣ :=
  (Units.map (Int.castRingHom k).toMonoidHom).comp Equiv.Perm.sign

/-- The vectors of `k^n` whose coordinates add up to zero. -/
def standardSubspaceBook (k : Type*) [Field k] (n : ℕ) : Submodule k (Fin n → k) where
  carrier := {v | ∑ i, v i = 0}
  add_mem' {v w} hv hw := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *
    rw [hv, hw, add_zero]
  zero_mem' := by simp
  smul_mem' c v hv := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at *
    rw [hv, mul_zero]

/-- **Sign and standard representations.** Let $n \ge 2$ and let $k$ be a field with
$1 + 1 \ne 0$.
1. The trivial and sign representations are the only linear characters of $S_n$ over $k$, and
they differ.
2. If the characteristic of $k$ does not divide $n$, then $k^n = L \oplus V_0$, where $L$ is the
line of $(1, \dots, 1)$, a trivial representation, and $V_0$ is the standard representation.

In Lean: every `χ : Perm (Fin n) →* kˣ` is `1` or the sign, which differ. If `(n : k) ≠ 0`, the
line of the constant vector and the vectors with coordinate sum zero are complements; the first
is fixed and the second is kept by each permutation of the coordinates. -/
@[book "prop:rgal-sign-standard"]
theorem rgal_sign_standard {k : Type*} [Field k] (n : ℕ) (hn : 2 ≤ n) (h2 : (2 : k) ≠ 0) :
    (∀ χ : Equiv.Perm (Fin n) →* kˣ, χ = 1 ∨ χ = signUnitsBook k n) ∧
    (1 : Equiv.Perm (Fin n) →* kˣ) ≠ signUnitsBook k n ∧
    ((n : k) ≠ 0 →
      IsCompl (Submodule.span k {fun _ => (1 : k)}) (standardSubspaceBook k n) ∧
      (∀ σ : Equiv.Perm (Fin n), (fun _ => (1 : k)) ∘ σ = fun _ => (1 : k)) ∧
      ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k),
        v ∈ standardSubspaceBook k n → v ∘ σ ∈ standardSubspaceBook k n) := by
  have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  set τ := Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ with hτdef
  have hsgn : ∀ s : Equiv.Perm (Fin n), s.IsSwap → signUnitsBook k n s = -1 := by
    intro s hs
    ext
    simp [signUnitsBook, hs.sign_eq]
  refine ⟨fun χ => ?_, fun h => ?_, fun hn0 => ⟨?_, fun σ => rfl, fun σ v hv => ?_⟩⟩
  · have hconj : ∀ s : Equiv.Perm (Fin n), s.IsSwap → χ s = χ τ := by
      rintro s ⟨x, y, hxy, rfl⟩
      obtain ⟨c, hc⟩ := Equiv.Perm.isConj_swap hxy h0
      have h := congrArg χ hc.eq
      rw [map_mul, map_mul, mul_comm (χ _) (χ (Equiv.swap x y))] at h
      exact mul_right_cancel h
    have hsq : (χ τ : k) * (χ τ : k) = 1 := by
      rw [← Units.val_mul, ← map_mul, hτdef, Equiv.swap_mul_self, map_one, Units.val_one]
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · left
      refine MonoidHom.eq_of_eqOn_denseM Equiv.Perm.mclosure_isSwap fun s hs => ?_
      rw [hconj s hs, MonoidHom.one_apply]
      exact Units.ext h
    · right
      refine MonoidHom.eq_of_eqOn_denseM Equiv.Perm.mclosure_isSwap fun s hs => ?_
      rw [hconj s hs, hsgn s hs]
      exact Units.ext (by rw [h, Units.val_neg, Units.val_one])
  · have := congrArg (fun f : Equiv.Perm (Fin n) →* kˣ => (f τ : k)) h
    simp only [MonoidHom.one_apply, Units.val_one] at this
    rw [hsgn τ ⟨_, _, h0, rfl⟩, Units.val_neg, Units.val_one] at this
    exact h2 (by linear_combination this)
  · constructor
    · rw [Submodule.disjoint_def]
      intro x hx hx'
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have hs : ∑ _i : Fin n, a = 0 := by simpa [standardSubspaceBook] using hx'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      have ha : a = 0 := (mul_eq_zero.mp hs).resolve_left hn0
      rw [ha, zero_smul]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      rw [Submodule.mem_sup]
      refine ⟨((∑ i, v i) / n) • fun _ => (1 : k), Submodule.smul_mem _ _
        (Submodule.subset_span rfl), v - ((∑ i, v i) / n) • fun _ => (1 : k), ?_, by abel⟩
      change ∑ i, ((v - ((∑ j, v j) / n) • (fun _ => (1 : k)) : Fin n → k) i) = 0
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
  · change ∑ i, v (σ i) = 0
    rw [Equiv.sum_comp σ v]
    exact hv

end Math3.A8
