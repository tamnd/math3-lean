/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.ZMod.Aut
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Math3.A3.Ch02SubgroupsCosets

/-!
# A3 Chapter 3: Homomorphisms and Quotients

This module states and proves the results of Chapter 3 of the volume A3 Groups. It uses the
names of Mathlib: `G →* H` for a homomorphism, `MonoidHom.ker` and `MonoidHom.range` for the
kernel and the image, `MulAut G` for the automorphism group, `MulAut.conj` for conjugation,
`Subgroup.center` for the center, `Subgroup.Normal` for a normal subgroup, `G ⧸ N` for the
quotient group, `QuotientGroup.lift` for the map out of a quotient, `commutator G` for the
commutator subgroup and `Group.Abelianization G` for the abelianization.

A normal subgroup of the book is a subgroup with `gNg⁻¹ = N` for every `g`. The module proves
that this agrees with `Subgroup.Normal`. In Mathlib the automorphisms of the additive group
`ℤ/n` form the group `MulAut (Multiplicative (ZMod n))`, and the module states the
isomorphism of `prop:hom-aut-cyclic` with this group.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A3

open scoped Pointwise commutatorElement

variable {G G₁ G₂ : Type*} [Group G] [Group G₁] [Group G₂]

/-- **Definition (Homomorphism).** Let `G` and `H` be groups. A homomorphism from `G` to `H` is a
map `φ : G → H` with `φ(ab) = φ(a) φ(b)` for all `a`, `b` in `G`. In Mathlib it is a bundled
map `G →* H`. -/
@[book "def:hom-homomorphism"]
abbrev Homomorphism (G G₁ : Type*) [Group G] [Group G₁] : Type _ :=
  G →* G₁

/-- A map `f : G → H` is a homomorphism exactly when `f(ab) = f(a) f(b)` for all `a` and `b`. -/
theorem exists_homomorphism_iff (f : G → G₁) :
    (∃ φ : Homomorphism G G₁, ⇑φ = f) ↔ ∀ a b, f (a * b) = f a * f b := by
  constructor
  · rintro ⟨φ, rfl⟩ a b
    exact map_mul φ a b
  · intro h
    exact ⟨MonoidHom.mk' f h, rfl⟩

/-- **Proposition (First properties).** Let `φ : G → H` be a homomorphism. Then `φ(e) = e`,
`φ(g⁻¹) = φ(g)⁻¹` and `φ(g^k) = φ(g)^k` for every integer `k`, the order of `φ(g)` divides
the order of `g`, and the composite `ψ ∘ φ` with a homomorphism `ψ : H → K` is a
homomorphism. In Mathlib an element of infinite order has order `0`, so the divisibility holds
for every `g`. -/
@[book "prop:hom-basic"]
theorem hom_basic (φ : G →* G₁) :
    φ 1 = 1 ∧ (∀ g, φ g⁻¹ = (φ g)⁻¹) ∧ (∀ (g : G) (k : ℤ), φ (g ^ k) = φ g ^ k) ∧
      (∀ g, orderOf (φ g) ∣ orderOf g) ∧ ∀ ψ : G₁ →* G₂, ∃ χ : G →* G₂, ⇑χ = ψ ∘ φ :=
  ⟨map_one φ, map_inv φ, map_zpow φ, orderOf_map_dvd φ, fun ψ => ⟨ψ.comp φ, rfl⟩⟩

/-- **Definition (Kernel and image).** The kernel of a homomorphism `φ : G → H` is the set
`ker φ = {g ∈ G : φ(g) = e}`. In Mathlib it is the subgroup `φ.ker`. -/
@[book "def:hom-kernel"]
abbrev kernel (φ : G →* G₁) : Subgroup G :=
  φ.ker

/-- **Definition (Kernel and image).** The image of a homomorphism `φ : G → H` is the set
`im φ = {φ(g) : g ∈ G}`. In Mathlib it is the subgroup `φ.range`. -/
@[book "def:hom-kernel"]
abbrev imageHom (φ : G →* G₁) : Subgroup G₁ :=
  φ.range

/-- **Proposition (Kernel and image are subgroups).** The kernel of a homomorphism
`φ : G → H` is a subgroup of `G`, and its image is a subgroup of `H`. -/
@[book "prop:hom-kernel-image"]
theorem kernel_image (φ : G →* G₁) :
    IsSubgroup {g : G | φ g = 1} ∧ IsSubgroup (Set.range φ) := by
  rw [isSubgroup_iff, isSubgroup_iff]
  refine ⟨⟨kernel φ, ?_⟩, ⟨imageHom φ, φ.coe_range⟩⟩
  ext g
  exact MonoidHom.mem_ker

/-- **Proposition (Injective exactly when the kernel is trivial).** Let `φ : G → H` be a
homomorphism and `a`, `b ∈ G`. Then `φ(a) = φ(b)` exactly when `a⁻¹b ∈ ker φ`. So the fibre of
`φ` over `φ(a)` is the left coset `a ker φ`, and `φ` is one to one exactly when
`ker φ = {e}`. -/
@[book "prop:hom-injective-kernel"]
theorem injective_kernel (φ : G →* G₁) :
    (∀ a b, φ a = φ b ↔ a⁻¹ * b ∈ φ.ker) ∧ (∀ a, φ ⁻¹' {φ a} = a • (φ.ker : Set G)) ∧
      (Function.Injective φ ↔ φ.ker = ⊥) := by
  have h1 : ∀ a b, φ a = φ b ↔ a⁻¹ * b ∈ φ.ker := by
    intro a b
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  refine ⟨h1, fun a => ?_, (MonoidHom.ker_eq_bot_iff φ).symm⟩
  ext b
  rw [mem_leftCoset_iff, SetLike.mem_coe, ← h1, Set.mem_preimage, Set.mem_singleton_iff]
  exact eq_comm

/-- **Definition (Automorphism).** An automorphism of a group `G` is an isomorphism from `G` to
`G`. The automorphisms form a group `Aut(G)` under composition. In Mathlib it is
`MulAut G`. -/
@[book "def:hom-automorphism"]
abbrev Automorphism (G : Type*) [Group G] : Type _ :=
  MulAut G

/-- The product in `Aut(G)` is the composite of maps. -/
theorem automorphism_mul_apply (σ τ : Automorphism G) (x : G) : (σ * τ) x = σ (τ x) :=
  rfl

/-- **Proposition (Automorphisms of a cyclic group).** The map `k ↦ μ_k`, where `μ_k(x) = kx`,
is an isomorphism from the group of units `U(n)` to `Aut(ℤ/n)`. In Mathlib the automorphisms of
the additive group `ℤ/n` are the group `MulAut (Multiplicative (ZMod n))`. -/
@[book "prop:hom-aut-cyclic"]
theorem aut_cyclic (n : ℕ) :
    ∃ e : UnitsMod n ≃* MulAut (Multiplicative (ZMod n)), ∀ (k : UnitsMod n) (x : ZMod n),
      e k (Multiplicative.ofAdd x) = Multiplicative.ofAdd ((k : ZMod n) * x) := by
  refine ⟨((MulAutMultiplicative (G := ZMod n)).trans
    (AddEquiv.toMultiplicative (ZMod.AddAutEquivUnits n))).symm, fun k x => ?_⟩
  rfl

/-- **Definition (Conjugation).** Conjugation by `g` is the map `c_g : G → G`,
`c_g(x) = gxg⁻¹`. In Mathlib it is the automorphism `MulAut.conj g`. -/
@[book "def:hom-conjugation"]
abbrev conjugation (g : G) : MulAut G :=
  MulAut.conj g

/-- Conjugation by `g` sends `x` to `gxg⁻¹`. -/
theorem conjugation_apply (g x : G) : conjugation g x = g * x * g⁻¹ :=
  MulAut.conj_apply g x

/-- **Definition (Conjugation).** Two elements `x` and `y` are conjugate when `y = gxg⁻¹` for
some `g` in `G`. -/
@[book "def:hom-conjugation"]
def AreConjugate (x y : G) : Prop :=
  ∃ g : G, y = g * x * g⁻¹

/-- Conjugate elements in the sense of the book are conjugate in the sense of Mathlib. -/
theorem areConjugate_iff_isConj (x y : G) : AreConjugate x y ↔ IsConj x y := by
  rw [isConj_iff]
  exact exists_congr fun g => eq_comm

/-- **Definition (Center).** The center of `G` is the set `Z(G) = {z ∈ G : zg = gz}` of the
elements that commute with every element. In Mathlib it is `Subgroup.center G`. -/
@[book "def:hom-center"]
abbrev center (G : Type*) [Group G] : Subgroup G :=
  Subgroup.center G

/-- An element `z` is in the center exactly when `zg = gz` for every `g`. -/
theorem mem_center_iff' (z : G) : z ∈ center G ↔ ∀ g, z * g = g * z := by
  rw [Subgroup.mem_center_iff]
  exact forall_congr' fun g => eq_comm

/-- **Definition (Normal subgroup).** A subgroup `N` of `G` is normal when `gNg⁻¹ = N` for every
`g` in `G`, where `gNg⁻¹ = {gng⁻¹ : n ∈ N}`. -/
@[book "def:hom-normal"]
def IsNormal (N : Subgroup G) : Prop :=
  ∀ g : G, (fun n => g * n * g⁻¹) '' (N : Set G) = N

/-- A normal subgroup of the book is a normal subgroup `Subgroup.Normal` of Mathlib. -/
theorem isNormal_iff (N : Subgroup G) : IsNormal N ↔ N.Normal := by
  constructor
  · intro h
    refine ⟨fun n hn g => ?_⟩
    rw [← SetLike.mem_coe, ← h g]
    exact ⟨n, hn, rfl⟩
  · intro hN g
    ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact hN.conj_mem n hn g
    · intro hx
      exact ⟨g⁻¹ * x * g, by simpa using hN.conj_mem x hx g⁻¹, by simp [mul_assoc]⟩

/-- **Proposition (Tests for normality).** For a subgroup `N` of `G` the following are
equivalent: `gng⁻¹ ∈ N` for all `g ∈ G` and `n ∈ N`; `gNg⁻¹ = N` for all `g`, so `N` is
normal; `gN = Ng` for all `g`; every left coset of `N` is a right coset of `N`. The right coset
`Ng` is `MulOpposite.op g • N` in Mathlib. -/
@[book "prop:hom-normal-test"]
theorem normal_test (N : Subgroup G) :
    ((∀ g : G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) ↔ IsNormal N) ∧
      (IsNormal N ↔ ∀ g : G, g • (N : Set G) = MulOpposite.op g • (N : Set G)) ∧
      ((∀ g : G, g • (N : Set G) = MulOpposite.op g • (N : Set G)) ↔
        ∀ g : G, ∃ g' : G, g • (N : Set G) = MulOpposite.op g' • (N : Set G)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isNormal_iff]
    exact ⟨fun h => ⟨fun n hn g => h g n hn⟩, fun h g n hn => h.conj_mem n hn g⟩
  · rw [isNormal_iff]
    exact normal_iff_eq_cosets N
  · refine ⟨fun h g => ⟨g, h g⟩, fun h g => ?_⟩
    obtain ⟨g', hg'⟩ := h g
    have hg : g ∈ MulOpposite.op g' • (N : Set G) := by
      rw [← hg', mem_leftCoset_iff, inv_mul_cancel]
      exact N.one_mem
    rw [mem_rightCoset_iff] at hg
    rw [hg', (rightCoset_eq_iff N).2 hg]

/-- **Proposition (Kernels are normal).** The kernel of a homomorphism `φ : G → H` is a normal
subgroup of `G`. -/
@[book "prop:hom-kernel-normal"]
theorem kernel_normal (φ : G →* G₁) : φ.ker.Normal :=
  inferInstance

/-- **Proposition (Index two).** A subgroup `N` of index `2` in `G` is normal. -/
@[book "prop:hom-index-two"]
theorem index_two_normal {N : Subgroup G} (h : N.index = 2) : N.Normal :=
  Subgroup.normal_of_index_eq_two h

/-- **Proposition (The quotient group).** Let `N` be a subgroup of `G`. The rule
`(aN)(bN) = abN` on the left cosets of `N` is well defined exactly when `N` is normal. -/
@[book "prop:hom-quotient-group"]
theorem coset_mul_well_defined_iff (N : Subgroup G) :
    (∀ a a' b b' : G, a • (N : Set G) = a' • (N : Set G) → b • (N : Set G) = b' • (N : Set G) →
        (a * b) • (N : Set G) = (a' * b') • (N : Set G)) ↔ N.Normal := by
  simp_rw [leftCoset_eq_iff]
  constructor
  · intro h
    refine ⟨fun n hn g => ?_⟩
    have := h 1 n g⁻¹ g⁻¹ (by simpa using hn) (by simp)
    simpa [mul_assoc] using this
  · intro hN a a' b b' ha hb
    have h2 := N.mul_mem (hN.conj_mem _ ha b⁻¹) hb
    simpa [mul_assoc] using h2

/-- **Proposition (The quotient group).** If `N` is normal, the set `G/N` of the left cosets of
`N` is a group under `(aN)(bN) = abN`, with identity `N = eN` and with `(aN)⁻¹ = a⁻¹N`. The
group `G/N` has `[G : N]` elements, and `|G| = |G/N| |N|`. -/
@[book "prop:hom-quotient-group"]
theorem quotient_group (N : Subgroup G) [N.Normal] :
    ((1 : G) : G ⧸ N) = 1 ∧ (∀ a b : G, ((a * b : G) : G ⧸ N) = a * b) ∧
      (∀ a : G, ((a⁻¹ : G) : G ⧸ N) = (a : G ⧸ N)⁻¹) ∧ Nat.card (G ⧸ N) = N.index ∧
      Nat.card G = Nat.card (G ⧸ N) * Nat.card N :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl, rfl, N.card_eq_card_quotient_mul_card_subgroup⟩

/-- **Definition (Quotient group).** Let `N` be a normal subgroup of `G`. The group `G/N` is the
quotient group of `G` by `N`. In Mathlib it is `G ⧸ N`. -/
@[book "def:hom-quotient-group"]
abbrev QuotGroup (N : Subgroup G) : Type _ :=
  G ⧸ N

/-- **Definition (Quotient group).** The map `π : G → G/N`, `π(a) = aN`, is the quotient map.
In Mathlib it is `QuotientGroup.mk' N`. -/
@[book "def:hom-quotient-group"]
abbrev quotientMap (N : Subgroup G) [N.Normal] : G →* QuotGroup N :=
  QuotientGroup.mk' N

/-- The quotient map sends `a` to its coset `aN`. -/
theorem quotientMap_apply (N : Subgroup G) [N.Normal] (a : G) :
    quotientMap N a = (a : G ⧸ N) :=
  rfl

/-- **Proposition (Maps out of a quotient).** Let `N` be normal in `G`, and let `φ : G → H` be a
homomorphism with `N ⊆ ker φ`. Then exactly one homomorphism `φ̄ : G/N → H` has
`φ̄(aN) = φ(a)` for all `a`. Its image is `im φ`, and its kernel is `{aN : a ∈ ker φ}`. In
Mathlib `φ̄` is `QuotientGroup.lift N φ`. -/
@[book "prop:hom-universal"]
theorem universal (N : Subgroup G) [N.Normal] (φ : G →* G₁) (hN : N ≤ φ.ker) :
    (∃! ψ : G ⧸ N →* G₁, ∀ a : G, ψ a = φ a) ∧
      (QuotientGroup.lift N φ hN).range = φ.range ∧
      (QuotientGroup.lift N φ hN).ker = φ.ker.map (QuotientGroup.mk' N) := by
  refine ⟨⟨QuotientGroup.lift N φ hN, fun a => rfl, fun ψ hψ => ?_⟩, ?_, ?_⟩
  · exact MonoidHom.ext fun x => QuotientGroup.induction_on x fun a => hψ a
  · ext y
    rw [MonoidHom.mem_range, MonoidHom.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  · rw [QuotientGroup.ker_lift]

/-- **Theorem (First isomorphism theorem).** Let `φ : G → H` be a homomorphism. Then
`G / ker φ ≅ im φ`, by the isomorphism `φ̄(a ker φ) = φ(a)`. -/
@[book "thm:hom-first-isomorphism"]
theorem first_isomorphism (φ : G →* G₁) :
    ∃ e : G ⧸ φ.ker ≃* φ.range, ∀ a : G, (e a : G₁) = φ a :=
  ⟨QuotientGroup.quotientKerEquivRange φ, fun _ => rfl⟩

/-- **Theorem (Second isomorphism theorem).** Let `H` be a subgroup and `N` a normal subgroup
of `G`. Then `HN = {hn : h ∈ H, n ∈ N}` is a subgroup of `G`, `N` is normal in `HN`, `H ∩ N` is
normal in `H`, and `HN/N ≅ H/(H ∩ N)`. In Mathlib the subgroup `HN` is `H ⊔ N`, and `N` and
`H ∩ N`, seen as subgroups of `HN` and of `H`, are `N.subgroupOf (H ⊔ N)` and
`N.subgroupOf H`. -/
@[book "thm:hom-second-isomorphism"]
theorem second_isomorphism (H N : Subgroup G) [N.Normal] :
    ((H ⊔ N : Subgroup G) : Set G) = (H : Set G) * N ∧ (N.subgroupOf (H ⊔ N)).Normal ∧
      (N.subgroupOf H).Normal ∧
      Nonempty ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N) ≃* H ⧸ N.subgroupOf H) :=
  ⟨Subgroup.mul_normal H N, inferInstance, inferInstance,
    ⟨(QuotientGroup.quotientInfEquivProdNormalQuotient H N).symm⟩⟩

/-- **Theorem (Third isomorphism theorem).** Let `K` and `N` be normal subgroups of `G` with
`K ⊆ N`. Then `N/K` is a normal subgroup of `G/K`, and `(G/K)/(N/K) ≅ G/N`. In Mathlib the
subgroup `N/K` of `G/K` is the image of `N` under the quotient map. -/
@[book "thm:hom-third-isomorphism"]
theorem third_isomorphism (K N : Subgroup G) [K.Normal] [N.Normal] (h : K ≤ N) :
    (N.map (QuotientGroup.mk' K)).Normal ∧
      Nonempty ((G ⧸ K) ⧸ N.map (QuotientGroup.mk' K) ≃* G ⧸ N) :=
  ⟨inferInstance, ⟨QuotientGroup.quotientQuotientEquivQuotient K N h⟩⟩

/-- **Theorem (Correspondence theorem).** Let `N` be normal in `G`, with quotient map
`π : G → G/N`. The map `H ↦ H/N = π(H)` is a bijection from the subgroups of `G` that contain
`N` to the subgroups of `G/N`, with inverse `H̄ ↦ π⁻¹(H̄)`. It keeps inclusion and the index,
and `H` is normal in `G` exactly when `H/N` is normal in `G/N`. In Mathlib the bijection that
keeps inclusion is `QuotientGroup.comapMk'OrderIso N`. -/
@[book "thm:hom-correspondence"]
theorem correspondence (N : Subgroup G) [N.Normal] :
    (∃ e : Subgroup (G ⧸ N) ≃o Set.Ici N,
        ∀ L, (e L : Subgroup G) = L.comap (QuotientGroup.mk' N)) ∧
      (∀ H : Subgroup G, N ≤ H → (H.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = H) ∧
      (∀ L : Subgroup (G ⧸ N), (L.comap (QuotientGroup.mk' N)).map (QuotientGroup.mk' N) = L) ∧
      (∀ H : Subgroup G, N ≤ H → (H.map (QuotientGroup.mk' N)).index = H.index) ∧
      ∀ H : Subgroup G, N ≤ H → (H.Normal ↔ (H.map (QuotientGroup.mk' N)).Normal) := by
  have hcm : ∀ H : Subgroup G, N ≤ H →
      (H.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = H := fun H hH => by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 hH]
  refine ⟨⟨QuotientGroup.comapMk'OrderIso N, fun L => rfl⟩, hcm,
    fun L => Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) L,
    fun H hH => H.index_map_eq (QuotientGroup.mk'_surjective N) (by rwa [QuotientGroup.ker_mk']),
    fun H hH => ⟨fun h => h.map _ (QuotientGroup.mk'_surjective N), fun h => ?_⟩⟩
  have h2 := h.comap (QuotientGroup.mk' N)
  rwa [hcm H hH] at h2

/-- **Definition (Commutator and commutator subgroup).** The commutator of `a` and `b` is
`[a, b] = aba⁻¹b⁻¹`. In Mathlib it is `⁅a, b⁆`. -/
@[book "def:hom-commutator-subgroup"]
abbrev commutatorOf (a b : G) : G :=
  ⁅a, b⁆

/-- The commutator `[a, b]` is `aba⁻¹b⁻¹`. -/
theorem commutatorOf_eq (a b : G) : commutatorOf a b = a * b * a⁻¹ * b⁻¹ :=
  commutatorElement_def a b

/-- **Definition (Commutator and commutator subgroup).** The commutator subgroup `G'` of `G` is
the subgroup generated by all commutators. In Mathlib it is `commutator G`. -/
@[book "def:hom-commutator-subgroup"]
abbrev commutatorSubgroup (G : Type*) [Group G] : Subgroup G :=
  commutator G

/-- The commutator subgroup is generated by the commutators. -/
theorem commutatorSubgroup_eq_closure :
    commutatorSubgroup G = Subgroup.closure {g | ∃ a b : G, ⁅a, b⁆ = g} :=
  commutator_eq_closure G

/-- **Definition (Commutator and commutator subgroup).** The quotient `G/G'` is the
abelianization of `G`. In Mathlib it is `Group.Abelianization G`. -/
@[book "def:hom-commutator-subgroup"]
abbrev AbelianizationOf (G : Type*) [Group G] : Type _ :=
  Group.Abelianization G

/-- The abelianization is the quotient `G/G'`. -/
theorem abelianizationOf_eq : AbelianizationOf G = (G ⧸ commutator G) :=
  rfl

/-- **Proposition (The largest abelian quotient).** The commutator subgroup `G'` is a normal
subgroup of `G`, and `G/G'` is abelian. -/
@[book "prop:hom-abelianization"]
theorem abelianization_normal :
    (commutator G).Normal ∧ IsMulCommutative (G ⧸ commutator G) :=
  ⟨inferInstance, Subgroup.Normal.quotient_commutative_iff_commutator_le.2 le_rfl⟩

/-- **Proposition (The largest abelian quotient).** For a normal subgroup `N`, the quotient
`G/N` is abelian exactly when `G' ⊆ N`. -/
@[book "prop:hom-abelianization"]
theorem quotient_abelian_iff (N : Subgroup G) [N.Normal] :
    IsMulCommutative (G ⧸ N) ↔ commutator G ≤ N :=
  Subgroup.Normal.quotient_commutative_iff_commutator_le

/-- **Proposition (The largest abelian quotient).** Every homomorphism `φ` from `G` to an
abelian group `A` is `φ̄ ∘ π` for exactly one homomorphism `φ̄ : G/G' → A`. -/
@[book "prop:hom-abelianization"]
theorem abelianization_universal {A : Type*} [Group A] [IsMulCommutative A] (φ : G →* A) :
    ∃! ψ : Group.Abelianization G →* A, ψ.comp Group.Abelianization.of = φ :=
  ⟨Group.Abelianization.lift φ, MonoidHom.ext fun x => Group.Abelianization.lift_apply_of φ x,
    fun ψ hψ => MonoidHom.ext fun _ =>
      Group.Abelianization.lift_unique φ ψ fun y => DFunLike.congr_fun hψ y⟩

end Math3.A3
