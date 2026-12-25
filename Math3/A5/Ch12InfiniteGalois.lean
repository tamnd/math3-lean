/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup
import Math3.Core

/-!
# A5 Galois Theory, Chapter 12: infinite Galois theory

This file states the chapter on Galois groups of infinite extensions. It covers:

* the profinite integers, inverse limits and profinite groups;
* the finite Galois pieces of a Galois extension and the Galois group as an inverse limit;
* the extension of embeddings to automorphisms;
* the Krull topology and its open and closed subgroups;
* the fundamental theorem of infinite Galois theory.

Not stated here: the algebraic closure of a finite field built as a union, its Galois group, the
profinite integers as a product of the $\ell$-adic integers, the Galois groups of the cyclotomic
towers, the field of the square roots of the primes and its subgroups of index 2. The handbook
gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u v w w'

open IntermediateField
open scoped Pointwise Topology

namespace Math3.A5

/-- **Profinite integers.** A compatible family is a sequence $(a_n)_{n \geq 1}$ with
$a_n \in \mathbb{Z}/n$ and $a_n \equiv a_m \pmod m$ whenever $m \mid n$. The profinite integers
$\widehat{\mathbb{Z}}$ are the compatible families, added and multiplied level by level.

In Lean: the subring of the product of the rings `ZMod n` over `n : ℕ+` made of the compatible
families; "$a_n \equiv a_m \pmod m$" says that the reduction `ZMod.castHom` of $a_n$ modulo $m$
is $a_m$. -/
@[book "def:igal-zhat"]
def ZHatBook : Subring ((n : ℕ+) → ZMod n) where
  carrier := {a | ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), ZMod.castHom h (ZMod m) (a n) = a m}
  mul_mem' {a b} ha hb := by
    intro m n h
    change ZMod.castHom h (ZMod m) (a n * b n) = a m * b m
    rw [map_mul, ha m n h, hb m n h]
  one_mem' := by
    intro m n h
    exact map_one _
  add_mem' {a b} ha hb := by
    intro m n h
    change ZMod.castHom h (ZMod m) (a n + b n) = a m + b m
    rw [map_add, ha m n h, hb m n h]
  zero_mem' := by
    intro m n h
    exact map_zero _
  neg_mem' {a} ha := by
    intro m n h
    change ZMod.castHom h (ZMod m) (-a n) = -a m
    rw [map_neg, ha m n h]

/-- **Inverse limit.** Let $I$ be a directed set. An inverse system of groups over $I$ is a
family of groups $G_i$, $i \in I$, with a homomorphism $\pi_{ij} \colon G_j \to G_i$ for each
pair $i \leq j$. The maps must satisfy $\pi_{ii} = \mathrm{id}$ and
$\pi_{ij}\pi_{jk} = \pi_{ik}$ for $i \leq j \leq k$. Its inverse limit is the subgroup
$$ \varprojlim G_i = \Big\{ (g_i)_{i \in I} \in \prod_{i \in I} G_i :
  \pi_{ij}(g_j) = g_i \text{ for all } i \leq j \Big\} $$
of the product. The map $\pi_i \colon \varprojlim G_i \to G_i$ takes the $i$-th entry.

In Lean: the subgroup of the product. The set is a subgroup for any family of homomorphisms, so
the definition does not ask that $I$ be directed or that the maps satisfy the two rules; the
places that use an inverse system state these conditions. -/
@[book "def:igal-inverse-limit"]
def inverseLimitBook {I : Type w} [Preorder I] (G : I → Type w') [∀ i, Group (G i)]
    (π : ∀ i j : I, i ≤ j → G j →* G i) : Subgroup ((i : I) → G i) where
  carrier := {g | ∀ (i j : I) (h : i ≤ j), π i j h (g j) = g i}
  mul_mem' {a b} ha hb := by
    intro i j h
    change π i j h (a j * b j) = a i * b i
    rw [map_mul, ha i j h, hb i j h]
  one_mem' := by
    intro i j h
    exact map_one _
  inv_mem' {a} ha := by
    intro i j h
    change π i j h (a j)⁻¹ = (a i)⁻¹
    rw [map_inv, ha i j h]

/-- **Profinite group.** A profinite group is a group of the form $\varprojlim G_i$ for an
inverse system of finite groups $G_i$, together with the kernels of the maps $\pi_i$.

In Lean: a topological group $G$ is profinite when there is an inverse system of finite groups
over a directed set and an isomorphism of topological groups from $G$ to its inverse limit. Each
$G_i$ carries the discrete topology and the limit the topology of the product; in this topology
the kernels of the maps $\pi_i$ are a basis of the neighbourhoods of $1$, so it is the topology
that the kernels give. -/
@[book "def:igal-profinite-group"]
def IsProfiniteGroupBook (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (I : Type u) (_ : Preorder I) (_ : IsDirected I (· ≤ ·)) (H : I → Type u)
    (_ : ∀ i, Group (H i)) (_ : ∀ i, Finite (H i)) (_ : ∀ i, TopologicalSpace (H i))
    (_ : ∀ i, DiscreteTopology (H i)) (π : ∀ i j : I, i ≤ j → H j →* H i),
    (∀ (i : I) (h : i ≤ i), π i i h = MonoidHom.id (H i)) ∧
    (∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k),
      (π i j hij).comp (π j k hjk) = π i k (hij.trans hjk)) ∧
    Nonempty (G ≃ₜ* inverseLimitBook H π)

/-- **Finite Galois pieces.** Let $L/K$ be Galois, and let $\mathcal{E}$ be the set of
intermediate fields $E$ with $E/K$ finite Galois.

1. Each $\alpha \in L$ lies in some $E \in \mathcal{E}$.
2. If $E, E' \in \mathcal{E}$, then the compositum $EE'$ is in $\mathcal{E}$.
3. Each $\sigma \in \operatorname{Gal}(L/K)$ maps each $E \in \mathcal{E}$ onto itself.

In Lean: $\mathcal{E}$ is Mathlib's `FiniteGaloisIntermediateField K L`, and the compositum is
`E ⊔ E'`. Part 3 holds for every intermediate field that is Galois over $K$. -/
@[book "prop:igal-finite-pieces"]
theorem igal_finite_pieces (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] :
    (∀ α : L, ∃ E : FiniteGaloisIntermediateField K L, α ∈ E.toIntermediateField) ∧
      (∀ E E' : IntermediateField K L, FiniteDimensional K E → IsGalois K E →
        FiniteDimensional K E' → IsGalois K E' →
          FiniteDimensional K ↥(E ⊔ E') ∧ IsGalois K ↥(E ⊔ E')) ∧
      ∀ (σ : Gal(L/K)) (E : IntermediateField K L), IsGalois K E →
        E.map (σ : L →ₐ[K] L) = E := by
  refine ⟨fun α => ⟨FiniteGaloisIntermediateField.adjoin K {α},
    FiniteGaloisIntermediateField.subset_adjoin K {α} (Set.mem_singleton α)⟩,
    fun E E' _ _ _ _ => ⟨inferInstance, inferInstance⟩, fun σ E _ => ?_⟩
  exact IntermediateField.normal_iff_forall_map_eq'.mp inferInstance σ

/-- The restriction map $\operatorname{Gal}(E'/K) \to \operatorname{Gal}(E/K)$ for finite Galois
intermediate fields $E \subseteq E'$ of $L/K$. -/
noncomputable def galRestrictBook {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (E E' : FiniteGaloisIntermediateField K L) (h : E ≤ E') : Gal(E'/K) →* Gal(E/K) :=
  letI : Algebra E E' := RingHom.toAlgebra (Subsemiring.inclusion h)
  haveI : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  AlgEquiv.restrictNormalHom E

/-- **The Galois group as an inverse limit.** Let $L/K$ be Galois. Restriction gives an
isomorphism
$$ \operatorname{Gal}(L/K) \to \varprojlim_{E \in \mathcal{E}} \operatorname{Gal}(E/K) . $$
So $\operatorname{Gal}(L/K)$ is a profinite group.

In Lean: an isomorphism of groups onto `inverseLimitBook` for the restriction maps
`galRestrictBook`, whose entry at $E$ is the restriction to $E$. It comes from Mathlib's
`InfiniteGalois.mulEquivToLimit`.

Partial: The topology is left out. The statement does not show that the isomorphism is a
homeomorphism, which is what makes $\operatorname{Gal}(L/K)$ a profinite group. -/
@[book "thm:igal-galois-limit"]
theorem igal_galois_limit (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] :
    ∃ e : Gal(L/K) ≃* inverseLimitBook (fun E : FiniteGaloisIntermediateField K L => Gal(E/K))
      galRestrictBook, ∀ (σ : Gal(L/K)) (E : FiniteGaloisIntermediateField K L),
        (e σ).1 E = AlgEquiv.restrictNormalHom E σ :=
  ⟨(InfiniteGalois.mulEquivToLimit K L).trans
    { toFun := fun x => ⟨fun E => x.val (Opposite.op E),
        fun _ _ h => x.prop (CategoryTheory.homOfLE h).op⟩
      invFun := fun y => ⟨fun E => y.1 E.unop,
        fun {_ _} f => y.2 _ _ (CategoryTheory.leOfHom f.unop)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }, fun _ _ => rfl⟩

/-- **Extending embeddings.** Let $L/K$ be Galois with $L$ countable, and let $F$ be an
intermediate field. Each homomorphism $\rho \colon F \to L$ that fixes $K$ extends to an
automorphism of $L$.

In Lean: `AlgHom.liftNormal`; an endomorphism of an algebraic extension is bijective. The
countability of $L$ is not needed. -/
@[book "prop:igal-extend"]
theorem igal_extend {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (F : IntermediateField K L) (ρ : F →ₐ[K] L) : ∃ σ : Gal(L/K), ∀ x : F, σ x = ρ x := by
  refine ⟨AlgEquiv.ofBijective (ρ.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _),
    fun x => ?_⟩
  have h := ρ.liftNormal_commutes L x
  rw [IntermediateField.algebraMap_apply, Algebra.algebraMap_self_apply] at h
  exact h

/-- **Krull topology.** Let $L/K$ be Galois with group $G$. A subset $U \subseteq G$ is open in
the Krull topology when for each $\sigma \in U$ there is $E \in \mathcal{E}$ with
$\sigma N_E \subseteq U$. A subset is closed when its complement is open. The closure
$\overline{A}$ of $A \subseteq G$ is the set of $\sigma$ such that every $\sigma N_E$ meets $A$.

In Lean: the condition for $U$ to be open, with $N_E = \operatorname{Gal}(L/E)$ the subgroup
`E.fixingSubgroup`. The theorem `isKrullOpenBook_iff` shows that these are the open sets of
Mathlib's Krull topology on `Gal(L/K)`, and that the closure is as stated. -/
@[book "def:igal-krull"]
def IsKrullOpenBook {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (U : Set Gal(L/K)) : Prop :=
  ∀ σ ∈ U, ∃ E : FiniteGaloisIntermediateField K L, σ • (E.fixingSubgroup : Set Gal(L/K)) ⊆ U

/-- The sets $\sigma N_E$ are a basis of the neighbourhoods of $\sigma$ in the Krull topology. -/
theorem krull_nhds_basis {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (σ : Gal(L/K)) :
    (𝓝 σ).HasBasis (fun _ : FiniteGaloisIntermediateField K L => True)
      (fun E => σ • (E.fixingSubgroup : Set Gal(L/K))) := by
  have h1 : (𝓝 (1 : Gal(L/K))).HasBasis (fun _ : FiniteGaloisIntermediateField K L => True)
      (fun E => (E.fixingSubgroup : Set Gal(L/K))) :=
    ⟨fun t => by simp [InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois]⟩
  rw [← map_mul_left_nhds_one σ]
  exact h1.map (σ * ·)

/-- The book's open sets are the open sets of Mathlib's Krull topology, and the closure of a set
is as the book describes it. -/
theorem isKrullOpenBook_iff {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] :
    (∀ U : Set Gal(L/K), IsKrullOpenBook U ↔ IsOpen U) ∧
      ∀ A : Set Gal(L/K), closure A = {σ | ∀ E : FiniteGaloisIntermediateField K L,
        (σ • (E.fixingSubgroup : Set Gal(L/K)) ∩ A).Nonempty} := by
  refine ⟨fun U => ?_, fun A => ?_⟩
  · unfold IsKrullOpenBook
    rw [isOpen_iff_mem_nhds]
    refine forall₂_congr fun σ _ => ?_
    rw [(krull_nhds_basis σ).mem_iff]
    simp only [true_and]
  · ext σ
    rw [mem_closure_iff_nhds_basis' (krull_nhds_basis σ)]
    exact ⟨fun h E => h E trivial, fun h E _ => h E⟩

/-- **Open and closed subgroups.** Let $L/K$ be Galois with group $G$, and let $H$ be a
subgroup.

1. $\overline{H}$ is a subgroup that contains $H$, and $\overline{\overline{H}} = \overline{H}$.
   If $H \subseteq H'$, then $\overline{H} \subseteq \overline{H'}$.
2. For every intermediate field $F$, finite over $K$ or not, $\operatorname{Gal}(L/F)$ is closed.
3. $H$ is open exactly when it contains some $N_E$. An open subgroup is closed and has finite
   index.
4. A closed subgroup of finite index is open.

In Lean: $\overline{H}$ is `H.topologicalClosure`, the subgroup whose set is the closure of $H$,
for Mathlib's Krull topology. -/
@[book "prop:igal-closed-open"]
theorem igal_closed_open {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (H : Subgroup Gal(L/K)) :
    ((H.topologicalClosure : Set Gal(L/K)) = closure H ∧ H ≤ H.topologicalClosure ∧
      H.topologicalClosure.topologicalClosure = H.topologicalClosure ∧
      ∀ H' : Subgroup Gal(L/K), H ≤ H' → H.topologicalClosure ≤ H'.topologicalClosure) ∧
      (∀ F : IntermediateField K L, IsClosed (F.fixingSubgroup : Set Gal(L/K))) ∧
      (IsOpen (H : Set Gal(L/K)) ↔ ∃ E : FiniteGaloisIntermediateField K L, E.fixingSubgroup ≤ H) ∧
      (IsOpen (H : Set Gal(L/K)) → IsClosed (H : Set Gal(L/K)) ∧ H.FiniteIndex) ∧
      (IsClosed (H : Set Gal(L/K)) → H.FiniteIndex → IsOpen (H : Set Gal(L/K))) := by
  have hopen : IsOpen (H : Set Gal(L/K)) ↔
      ∃ E : FiniteGaloisIntermediateField K L, E.fixingSubgroup ≤ H := by
    constructor
    · intro h
      exact (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp
        (h.mem_nhds H.one_mem)
    · rintro ⟨E, hE⟩
      exact Subgroup.isOpen_of_mem_nhds H
        ((InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mpr ⟨E, hE⟩)
  refine ⟨⟨Subgroup.topologicalClosure_coe, H.le_topologicalClosure,
    le_antisymm (H.topologicalClosure.topologicalClosure_minimal le_rfl
      H.isClosed_topologicalClosure) H.topologicalClosure.le_topologicalClosure,
    fun H' h => Subgroup.topologicalClosure_mono h⟩,
    fun F => InfiniteGalois.fixingSubgroup_isClosed F, hopen, fun h => ⟨H.isClosed_of_isOpen h, ?_⟩,
    fun h _ => H.isOpen_of_isClosed_of_finiteIndex h⟩
  obtain ⟨E, hE⟩ := hopen.mp h
  have hfin : E.fixingSubgroup.FiniteIndex := by
    constructor
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  exact Subgroup.finiteIndex_of_le hE

/-- **Fundamental theorem of infinite Galois theory.** Let $L/K$ be Galois with $L$ countable,
and let $G = \operatorname{Gal}(L/K)$ with the Krull topology.

1. For every subgroup $H$ of $G$, $\operatorname{Gal}(L/L^H) = \overline{H}$.
2. The maps $F \mapsto \operatorname{Gal}(L/F)$ and $H \mapsto L^H$ are inverse bijections
   between the intermediate fields of $L/K$ and the closed subgroups of $G$. They reverse
   inclusion.
3. $F/K$ is finite exactly when $\operatorname{Gal}(L/F)$ is open, and then
   $[G : \operatorname{Gal}(L/F)] = [F : K]$.
4. $F/K$ is Galois exactly when $\operatorname{Gal}(L/F)$ is normal in $G$, and then restriction
   gives $G/\operatorname{Gal}(L/F) \cong \operatorname{Gal}(F/K)$.

In Lean: $\operatorname{Gal}(L/F)$ is `F.fixingSubgroup`, $L^H$ is `fixedField H` and
$\overline{H}$ is `H.topologicalClosure`. The bijection of item 2 is given by the two inverse
rules and the reversal of inclusion. The countability of $L$ is not needed.

Partial: The isomorphism of item 4 is shown to exist, but it is not shown to be the map given by
restriction to $F$. -/
@[book "thm:igal-fundamental"]
theorem igal_fundamental {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] :
    (∀ H : Subgroup Gal(L/K), (fixedField H).fixingSubgroup = H.topologicalClosure) ∧
      (∀ F : IntermediateField K L, fixedField F.fixingSubgroup = F) ∧
      (∀ H : Subgroup Gal(L/K), IsClosed (H : Set Gal(L/K)) → (fixedField H).fixingSubgroup = H) ∧
      (∀ F F' : IntermediateField K L, F ≤ F' ↔ F'.fixingSubgroup ≤ F.fixingSubgroup) ∧
      (∀ F : IntermediateField K L,
        FiniteDimensional K F ↔ IsOpen (F.fixingSubgroup : Set Gal(L/K))) ∧
      (∀ F : IntermediateField K L, FiniteDimensional K F →
        F.fixingSubgroup.index = Module.finrank K F) ∧
      (∀ F : IntermediateField K L, IsGalois K F ↔ F.fixingSubgroup.Normal) ∧
      ∀ (F : IntermediateField K L) [F.fixingSubgroup.Normal],
        Nonempty (Gal(L/K) ⧸ F.fixingSubgroup ≃* Gal(F/K)) := by
  refine ⟨fun H => ?_, fun F => InfiniteGalois.fixedField_fixingSubgroup F,
    fun H hH => InfiniteGalois.fixingSubgroup_fixedField ⟨H, hH⟩, fun F F' => ?_,
    fun F => (InfiniteGalois.isOpen_iff_finite F).symm,
    fun F _ => (IntermediateField.finrank_eq_fixingSubgroup_index L F).symm,
    fun F => (InfiniteGalois.normal_iff_isGalois F).symm, fun F hF => ?_⟩
  · let C : ClosedSubgroup Gal(L/K) := ⟨H.topologicalClosure, H.isClosed_topologicalClosure⟩
    have hC : (fixedField C.1).fixingSubgroup = C.1 := InfiniteGalois.fixingSubgroup_fixedField C
    have hH : H ≤ (fixedField H).fixingSubgroup :=
      (IntermediateField.le_fixedField_iff_le_fixingSubgroup H _).mp le_rfl
    apply le_antisymm
    · calc (fixedField H).fixingSubgroup ≤ (fixedField C.1).fixingSubgroup := by
            apply IntermediateField.fixingSubgroup_antitone
            apply (IntermediateField.le_fixedField_iff_le_fixingSubgroup H _).mpr
            rw [hC]
            exact H.le_topologicalClosure
        _ = H.topologicalClosure := hC
    · exact H.topologicalClosure_minimal hH (InfiniteGalois.fixingSubgroup_isClosed _)
  · constructor
    · exact fun h => IntermediateField.fixingSubgroup_antitone h
    · intro h
      rw [← InfiniteGalois.fixedField_fixingSubgroup F']
      exact (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr h
  · have : IsGalois K F := (InfiniteGalois.normal_iff_isGalois F).mp hF
    exact ⟨(QuotientGroup.quotientMulEquivOfEq
      (IntermediateField.restrictNormalHom_ker F).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (AlgEquiv.restrictNormalHom_surjective L))⟩

end Math3.A5
