/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.ClassEquation
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.GroupTheory.PGroup
import Math3.A3.Ch03HomomorphismsQuotients

/-!
# A3 Chapter 4: Group Actions

This module states and proves the results of Chapter 4 of the volume A3 Groups. It uses the
names of Mathlib: `MulAction G X` for an action, `MulAction.toPermHom` for the homomorphism to
the symmetric group, `MulAction.orbit` and `MulAction.stabilizer` for orbits and stabilizers,
`MulAction.fixedBy` and `MulAction.fixedPoints` for fixed points, `MulAction.IsPretransitive`
for a transitive action, `Subgroup.normalCore` for the kernel of the action on the cosets,
`conjugatesOf` for a conjugacy class, `Subgroup.centralizer` and `Subgroup.normalizer` for the
centralizer and the normalizer, and `IsPGroup` for a `p`-group.

A `p`-group of the book is a finite group of order `p^k`. In Mathlib `IsPGroup p G` asks that the
order of each element is a power of `p`. The module proves that the two agree for a finite group,
and this is `cor:act-p-group-orders`.

The second part of `prop:act-class-size`, on the number of conjugates of a subgroup, is not
stated: Mathlib has no lemma for it outside Sylow theory, and the proof needs the action of `G`
on its subgroups.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A3

variable {G X : Type*} [Group G]

/-- **Definition (Action).** An action of `G` on `X` is a map `G × X → X`, written `g • x`, with
`e • x = x` and `g • (h • x) = (gh) • x`. In Mathlib it is the class `MulAction G X`. -/
@[book "def:act-action"]
abbrev Action (G X : Type*) [Group G] : Type _ :=
  MulAction G X

/-- **Definition (Action).** The two laws of an action. -/
@[book "def:act-action"]
theorem action_laws [MulAction G X] :
    (∀ x : X, (1 : G) • x = x) ∧ ∀ (g h : G) (x : X), g • h • x = (g * h) • x :=
  ⟨one_smul G, fun g h x => smul_smul g h x⟩

/-- **Proposition (Actions and homomorphisms).** Let `G` act on `X`. Each map `σ_g : x ↦ g • x`
is a bijection with inverse `σ_{g⁻¹}`, and `g ↦ σ_g` is a homomorphism `G → S_X`. In Mathlib this
homomorphism is `MulAction.toPermHom G X`. -/
@[book "prop:act-action-hom"]
theorem action_hom [MulAction G X] (g : G) :
    Function.Bijective (fun x : X => g • x) ∧
      (MulAction.toPermHom G X g)⁻¹ = MulAction.toPermHom G X g⁻¹ ∧
      ∀ x : X, MulAction.toPermHom G X g x = g • x :=
  ⟨MulAction.bijective g, (map_inv _ g).symm, fun _ => rfl⟩

/-- **Proposition (Actions and homomorphisms).** Conversely, a homomorphism `ρ : G → S_X` gives
an action `g • x = ρ(g)(x)`. -/
@[book "prop:act-action-hom"]
abbrev actionOfHom (ρ : G →* Equiv.Perm X) : MulAction G X :=
  MulAction.compHom X ρ

/-- The action given by `ρ` is `g • x = ρ(g)(x)`. -/
@[book "prop:act-action-hom"]
theorem actionOfHom_smul (ρ : G →* Equiv.Perm X) (g : G) (x : X) :
    letI := actionOfHom ρ
    g • x = ρ g x :=
  rfl

/-- **Definition (Faithful action).** The kernel of an action of `G` on `X` is the set of the
`g` with `g • x = x` for every `x`. It is the kernel of `MulAction.toPermHom G X`. -/
@[book "def:act-faithful"]
abbrev actionKernel (G X : Type*) [Group G] [MulAction G X] : Subgroup G :=
  (MulAction.toPermHom G X).ker

/-- An element is in the kernel of the action when it fixes every point. -/
@[book "def:act-faithful"]
theorem mem_actionKernel_iff [MulAction G X] (g : G) :
    g ∈ actionKernel G X ↔ ∀ x : X, g • x = x := by
  rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff]
  exact Iff.rfl

/-- **Definition (Faithful action).** The action is faithful when its kernel is `{e}`. In Mathlib
a faithful action is the class `FaithfulSMul G X`. -/
@[book "def:act-faithful"]
theorem faithful_iff [MulAction G X] : FaithfulSMul G X ↔ actionKernel G X = ⊥ := by
  rw [MonoidHom.ker_eq_bot_iff]
  refine ⟨fun _ => MulAction.toPerm_injective, fun h => ⟨fun {g₁ g₂} hg => h ?_⟩⟩
  exact Equiv.ext hg

/-- **Definition (Orbit).** The orbit of `x` is the set `G • x = {g • x : g ∈ G}`. In Mathlib it
is `MulAction.orbit G x`. -/
@[book "def:act-orbit"]
abbrev orbit (G : Type*) [Group G] [MulAction G X] (x : X) : Set X :=
  MulAction.orbit G x

/-- A point is in the orbit of `x` when it is `g • x` for some `g`. -/
@[book "def:act-orbit"]
theorem mem_orbit_iff' [MulAction G X] (x y : X) : y ∈ orbit G x ↔ ∃ g : G, g • x = y :=
  MulAction.mem_orbit_iff

/-- **Proposition (Orbits form a partition).** The relation `x ∼ y` when `y = g • x` for some
`g` is an equivalence relation, its classes are the orbits, and each point lies in exactly one
orbit. -/
@[book "prop:act-orbits-partition"]
theorem orbits_partition [MulAction G X] :
    Equivalence (fun x y : X => ∃ g : G, g • x = y) ∧
      (∀ x y : X, (∃ g : G, g • x = y) ↔ y ∈ orbit G x) ∧
      ∀ x : X, ∃! O, O ∈ Set.range (fun y : X => orbit G y) ∧ x ∈ O := by
  refine ⟨⟨fun x => ⟨1, one_smul G x⟩, fun ⟨g, h⟩ => ⟨g⁻¹, by rw [← h, inv_smul_smul]⟩,
    fun ⟨g, h⟩ ⟨k, h'⟩ => ⟨k * g, by rw [mul_smul, h, h']⟩⟩,
    fun x y => MulAction.mem_orbit_iff.symm, fun x => ?_⟩
  refine ⟨orbit G x, ⟨⟨x, rfl⟩, MulAction.mem_orbit_self x⟩, ?_⟩
  rintro O ⟨⟨y, rfl⟩, hx⟩
  exact (MulAction.orbit_eq_iff.2 hx).symm

/-- **Definition (Stabilizer).** The stabilizer of `x` is the set `G_x = {g ∈ G : g • x = x}`. In
Mathlib it is the subgroup `MulAction.stabilizer G x`. -/
@[book "def:act-stabilizer"]
abbrev stabilizer (G : Type*) [Group G] [MulAction G X] (x : X) : Subgroup G :=
  MulAction.stabilizer G x

/-- An element is in the stabilizer of `x` when it fixes `x`. -/
@[book "def:act-stabilizer"]
theorem mem_stabilizer_iff' [MulAction G X] (x : X) (g : G) :
    g ∈ stabilizer G x ↔ g • x = x :=
  MulAction.mem_stabilizer_iff

/-- **Proposition (Stabilizers are subgroups).** Each stabilizer `G_x` is a subgroup of `G`, and
the stabilizer of `g • x` is `g G_x g⁻¹`. -/
@[book "prop:act-stabilizer-subgroup"]
theorem stabilizer_subgroup [MulAction G X] (x : X) (g : G) :
    IsSubgroup {h : G | h • x = x} ∧
      stabilizer G (g • x) = (stabilizer G x).map (MulAut.conj g).toMonoidHom :=
  ⟨(isSubgroup_iff _).2 ⟨stabilizer G x, rfl⟩, MulAction.stabilizer_smul_eq_stabilizer_map_conj g x⟩

/-- **Definition (Fixed points and transitive actions).** The fixed-point set of `g` is
`X^g = {x : g • x = x}`. In Mathlib it is `MulAction.fixedBy X g`. -/
@[book "def:act-fixed-points"]
abbrev fixedSet (X : Type*) [MulAction G X] (g : G) : Set X :=
  MulAction.fixedBy X g

/-- **Definition (Fixed points and transitive actions).** The set `X^G` of the points fixed by
every element of `G`. In Mathlib it is `MulAction.fixedPoints G X`. -/
@[book "def:act-fixed-points"]
abbrev fixedSetAll (G X : Type*) [Group G] [MulAction G X] : Set X :=
  MulAction.fixedPoints G X

/-- **Definition (Fixed points and transitive actions).** The action is transitive when for all
`x`, `y` there is a `g` with `g • x = y`. In Mathlib it is the class
`MulAction.IsPretransitive G X`. -/
@[book "def:act-fixed-points"]
abbrev IsTransitive (G X : Type*) [Group G] [MulAction G X] : Prop :=
  MulAction.IsPretransitive G X

/-- The fixed points and the transitive actions of the book are those of Mathlib. -/
@[book "def:act-fixed-points"]
theorem fixed_points_iff [MulAction G X] (g : G) (x : X) :
    (x ∈ fixedSet X g ↔ g • x = x) ∧ (x ∈ fixedSetAll G X ↔ ∀ h : G, h • x = x) ∧
      (IsTransitive G X ↔ ∀ x y : X, ∃ h : G, h • x = y) :=
  ⟨MulAction.mem_fixedBy, MulAction.mem_fixedPoints, ⟨fun h => h.exists_smul_eq, fun h => ⟨h⟩⟩⟩

/-- **Theorem (Orbit-stabilizer theorem).** The map `g G_x ↦ g • x` is a well defined bijection
from the left cosets of `G_x` to the orbit `G • x`. So `|G • x| = [G : G_x]`, and
`|G| = |G • x| · |G_x|`. -/
@[book "thm:act-orbit-stabilizer"]
theorem orbit_stabilizer [MulAction G X] (x : X) :
    (∃ e : G ⧸ stabilizer G x ≃ orbit G x, ∀ g : G, (e g : X) = g • x) ∧
      (stabilizer G x).index = Nat.card (orbit G x) ∧
      Nat.card G = Nat.card (orbit G x) * Nat.card (stabilizer G x) :=
  ⟨⟨(MulAction.orbitEquivQuotientStabilizer G x).symm, fun _ => rfl⟩,
    (MulAction.index_stabilizer G x).trans (Nat.card_coe_set_eq _).symm,
    (Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G x)).symm.trans (Nat.card_prod _ _)⟩

/-- **Corollary (Orbit sizes divide the order).** If a finite group `G` acts on a set, the size
of every orbit divides `|G|`. The statement holds with `Nat.card G = 0` for an infinite `G`. -/
@[book "cor:act-orbit-divides"]
theorem orbit_card_dvd [MulAction G X] (x : X) : Nat.card (orbit G x) ∣ Nat.card G :=
  Dvd.intro _ (orbit_stabilizer x).2.2.symm

/-- **Theorem (Cayley's theorem).** Every group `G` is isomorphic to a subgroup of the symmetric
group `S_G`. In Mathlib this is `Equiv.Perm.subgroupOfMulAction`. -/
@[book "thm:act-cayley"]
theorem cayley : Nonempty (G ≃* (MulAction.toPermHom G G).range) :=
  ⟨Equiv.Perm.subgroupOfMulAction G G⟩

/-- **Theorem (Cayley's theorem).** A finite group of order `n` is isomorphic to a subgroup of
`S_n`: there is an injective homomorphism to `S_n`. -/
@[book "thm:act-cayley"]
theorem cayley_fin [Finite G] : ∃ f : G →* Equiv.Perm (Fin (Nat.card G)), Function.Injective f :=
  ⟨(Equiv.permCongrHom (Finite.equivFin G)).toMonoidHom.comp (MulAction.toPermHom G G),
    (Equiv.permCongrHom (Finite.equivFin G)).injective.comp MulAction.toPerm_injective⟩

/-- **Proposition (The action on the cosets).** Let `H` have index `n` in `G`. The kernel of the
action of `G` on the left cosets of `H` is `K = ⋂ aHa⁻¹`, a normal subgroup of `G` in `H`, and
`[G : K]` divides `n!`. In Mathlib `K` is `H.normalCore`. -/
@[book "prop:act-coset-action"]
theorem coset_action (H : Subgroup G) [H.FiniteIndex] :
    H.normalCore = (MulAction.toPermHom G (G ⧸ H)).ker ∧
      H.normalCore = ⨅ a : G, H.map (MulAut.conj a).toMonoidHom ∧
      H.normalCore.Normal ∧ H.normalCore ≤ H ∧ H.normalCore.index ∣ H.index.factorial := by
  refine ⟨H.normalCore_eq_ker, ?_, inferInstance, H.normalCore_le,
    H.index_normalCore_dvd_factorial_index⟩
  ext x
  rw [Subgroup.mem_iInf]
  constructor
  · intro h a
    have h' : ∀ b : G, b * x * b⁻¹ ∈ H := h
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    simpa using h' a⁻¹
  · intro h
    change ∀ b : G, b * x * b⁻¹ ∈ H
    intro b
    have hb := h b⁻¹
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, inv_inv] at hb
    exact hb

/-- **Corollary (Index the smallest prime).** Let `p` be the smallest prime that divides `|G|`.
Every subgroup of index `p` in `G` is normal. -/
@[book "cor:act-smallest-prime-index"]
theorem smallest_prime_index_normal (H : Subgroup G) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Nat.card G) (hmin : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q)
    (hH : H.index = p) : H.Normal := by
  have h1 : Nat.card G ≠ 1 := fun h => hp.one_lt.ne' (Nat.dvd_one.1 (h ▸ hdvd))
  have hmf : p = (Nat.card G).minFac :=
    le_antisymm (hmin _ (Nat.minFac_prime h1) (Nat.minFac_dvd _))
      (Nat.minFac_le_of_dvd hp.two_le hdvd)
  exact Subgroup.normal_of_index_eq_minFac_card (hH.trans hmf)

/-- **Definition (Conjugacy class).** The conjugacy class of `x` is the orbit of `x` under
conjugation, `cl(x) = {gxg⁻¹ : g ∈ G}`. In Mathlib it is `conjugatesOf x`. -/
@[book "def:act-conjugacy-class"]
abbrev conjClass (x : G) : Set G :=
  conjugatesOf x

/-- An element is in the class of `x` when it is `gxg⁻¹` for some `g`. -/
@[book "def:act-conjugacy-class"]
theorem mem_conjClass_iff (x y : G) : y ∈ conjClass x ↔ ∃ g : G, g * x * g⁻¹ = y :=
  isConj_iff

/-- **Definition (Centralizer and normalizer).** The centralizer of `x` is
`C_G(x) = {g : gx = xg}`. In Mathlib it is `Subgroup.centralizer {x}`. -/
@[book "def:act-centralizer"]
abbrev centralizerOf (x : G) : Subgroup G :=
  Subgroup.centralizer {x}

/-- An element is in the centralizer of `x` when it commutes with `x`. -/
@[book "def:act-centralizer"]
theorem mem_centralizerOf_iff (x g : G) : g ∈ centralizerOf x ↔ g * x = x * g :=
  Subgroup.mem_centralizer_singleton_iff

/-- **Definition (Centralizer and normalizer).** The normalizer of `H` is
`N_G(H) = {g : gHg⁻¹ = H}`. In Mathlib it is `Subgroup.normalizer H`. -/
@[book "def:act-centralizer"]
abbrev normalizerOf (H : Subgroup G) : Subgroup G :=
  Subgroup.normalizer (H : Set G)

/-- An element is in the normalizer of `H` when `gHg⁻¹ = H`. -/
@[book "def:act-centralizer"]
theorem mem_normalizerOf_iff (H : Subgroup G) (g : G) :
    g ∈ normalizerOf H ↔ H.map (MulAut.conj g).toMonoidHom = H :=
  Subgroup.mem_normalizer_iff_map_conj_eq

/-- **Proposition (Counting conjugates).** The class of `x` has `[G : C_G(x)]` elements, and its
size divides `|G|`. -/
@[book "prop:act-class-size"]
theorem class_size (x : G) :
    Nat.card (conjClass x) = (centralizerOf x).index ∧ Nat.card (conjClass x) ∣ Nat.card G := by
  have h : Nat.card (conjClass x) = (centralizerOf x).index :=
    (Nat.card_coe_set_eq _).trans (Subgroup.index_centralizer_eq_ncard x).symm
  exact ⟨h, h ▸ (centralizerOf x).index_dvd_card⟩

/-- **Theorem (The class equation).** For a finite group `G`,
`|G| = |Z(G)| + Σ [G : C_G(x_i)]`, with one `x_i` in each class with more than one element. Each
term of the sum is greater than 1 and divides `|G|`. In Mathlib the sum runs over the classes
`ConjClasses.noncenter G`. -/
@[book "thm:act-class-equation"]
theorem class_equation [Finite G] :
    Nat.card (Subgroup.center G) + ∑ᶠ c ∈ ConjClasses.noncenter G, Nat.card c.carrier =
        Nat.card G ∧
      ∀ c ∈ ConjClasses.noncenter G, 1 < Nat.card c.carrier ∧ Nat.card c.carrier ∣ Nat.card G := by
  refine ⟨Group.nat_card_center_add_sum_card_noncenter_eq_card (G := G), fun c hc => ⟨?_, ?_⟩⟩
  · rw [Nat.card_coe_set_eq]
    exact Set.one_lt_ncard_iff_nontrivial.2 hc
  · obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    have hx : (ConjClasses.mk x).carrier = conjClass x := by
      ext y
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
      exact isConj_comm
    rw [hx]
    exact (class_size x).2

/-- **Definition (p-group).** A `p`-group is a finite group whose order is a power `p^k`. -/
@[book "def:act-p-group"]
def IsPGroupOfCard (p : ℕ) (G : Type*) [Group G] : Prop :=
  Finite G ∧ ∃ k : ℕ, Nat.card G = p ^ k

/-- **Corollary (p-groups by element orders).** A finite group `G` is a `p`-group exactly when
the order of every element is a power of `p`. The second form is `IsPGroup p G` of Mathlib. -/
@[book "cor:act-p-group-orders"]
theorem isPGroupOfCard_iff {p : ℕ} [Fact p.Prime] [Finite G] :
    IsPGroupOfCard p G ↔ ∀ g : G, ∃ k : ℕ, orderOf g = p ^ k := by
  rw [IsPGroupOfCard, ← IsPGroup.iff_orderOf, IsPGroup.iff_card]
  exact ⟨fun h => h.2, fun h => ⟨inferInstance, h⟩⟩

/-- **Proposition (Fixed points of a p-group).** Let a `p`-group `P` act on a finite set `X`.
Then `|X| ≡ |X^P| (mod p)`. -/
@[book "prop:act-fixed-points-mod-p"]
theorem fixed_points_mod_p {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] (hP : IsPGroup p P)
    [MulAction P X] [Finite X] : Nat.card X ≡ Nat.card (fixedSetAll P X) [MOD p] :=
  hP.card_modEq_card_fixedPoints X

/-- **Proposition (The center of a p-group).** A `p`-group `P` with `|P| > 1` has a center with
more than one element. -/
@[book "prop:act-p-group-center"]
theorem p_group_center {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] (hP : IsPGroup p P)
    [Nontrivial P] [Finite P] : Nontrivial (Subgroup.center P) :=
  hP.center_nontrivial

/-- **Corollary (Groups of order p squared).** Every group of order `p²`, with `p` prime, is
abelian. -/
@[book "cor:act-order-p-squared"]
theorem order_p_squared_abelian {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p ^ 2) :
    IsAbelian G :=
  (IsPGroup.isMulCommutative_of_card_eq_prime_sq hG).is_comm.comm

/-- **Theorem (Burnside's lemma).** Let a finite group `G` act on a finite set `X`. The number of
orbits is the average number of fixed points: `Σ |X^g| = |X / G| · |G|`. -/
@[book "thm:act-burnside"]
theorem burnside [MulAction G X] [Finite G] [Finite X] :
    ∑ᶠ g : G, Nat.card (fixedSet X g) =
      Nat.card (MulAction.orbitRel.Quotient G X) * Nat.card G := by
  classical
  cases nonempty_fintype G
  cases nonempty_fintype X
  rw [finsum_eq_sum_of_fintype]
  simp only [Nat.card_eq_fintype_card]
  convert MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X

/-- **Theorem (Cauchy's theorem).** Let `G` be a finite group and `p` a prime that divides `|G|`.
Then `G` has an element of order `p`. -/
@[book "thm:act-cauchy"]
theorem cauchy [Finite G] (p : ℕ) [Fact p.Prime] (h : p ∣ Nat.card G) :
    ∃ g : G, orderOf g = p :=
  exists_prime_orderOf_dvd_card' p h

end Math3.A3
