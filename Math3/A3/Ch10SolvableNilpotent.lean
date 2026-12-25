/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Math3.A3.Ch09CompositionSeries

/-!
# A3 Chapter 10: Solvable and Nilpotent Groups

This module states and proves the results of Chapter 10 of the volume A3 Groups. It uses the
names of Mathlib: `Group.IsSolvable` for solvable groups, `Subgroup.derivedSeries` for the derived
series, `Group.IsNilpotent` for nilpotent groups, `Subgroup.IsDescendingCentralSeries` for central
series, `Subgroup.lowerCentralSeries` and `Subgroup.upperCentralSeries` for the two central
series, `Group.nilpotencyClass` for the class, and `NormalizerCondition` for the condition that
normalizers grow.

Mathlib defines a solvable group by its derived series. The module proves that this agrees with
the definition of the book by a subnormal series with abelian factors (`isSolvable_iff_series`).
The lower central series of Mathlib starts at index `0`, so `γ_{i+1}` of the book is
`Subgroup.lowerCentralSeries ⊤ i`.

The module does not state `prop:solv-composition`, which needs the composition series of
Chapter 9, `cor:solv-pq`, a case analysis with the Sylow theorems, or the theorems of Burnside
(`thm:solv-burnside`) and of Feit and Thompson (`thm:solv-feit-thompson`), which are not in
Mathlib.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A3

section Solvable

variable (G : Type*) [Group G]

/-- **Definition (Solvable group).** A group `G` is solvable when it has a subnormal series whose
factors are all abelian. Mathlib defines `Group.IsSolvable G` by the derived series, and
`isSolvable_iff_series` shows that the two definitions agree. -/
@[book "def:solv-solvable"]
abbrev IsSolvableGroup : Prop :=
  Group.IsSolvable G

/-- **Definition (Derived series).** Put `G^{(0)} = G` and `G^{(i+1)} = (G^{(i)})'`, the
commutator subgroup of `G^{(i)}`. In Mathlib this is `Subgroup.derivedSeries G`. -/
@[book "def:solv-derived-series"]
abbrev derived (i : ℕ) : Subgroup G :=
  Subgroup.derivedSeries G i

variable {G}

/-- **Lemma (The derived series is normal).** Let `φ` be an automorphism of `G`. Then
`φ(G^{(i)}) = G^{(i)}` for every `i`. -/
@[book "lem:solv-derived-normal"]
theorem derived_map_mulEquiv (φ : G ≃* G) (i : ℕ) :
    (Subgroup.derivedSeries G i).map φ.toMonoidHom = Subgroup.derivedSeries G i :=
  Subgroup.map_derivedSeries_eq (f := φ.toMonoidHom) φ.surjective i

/-- **Lemma (The derived series is normal).** Each `G^{(i)}` is a normal subgroup of `G`. -/
@[book "lem:solv-derived-normal"]
theorem derived_normal (i : ℕ) : (Subgroup.derivedSeries G i).Normal :=
  inferInstance

/-- The quotient `H / K` is abelian exactly when `[H, H] ⊆ K`. -/
theorem quotient_comm_iff (H K : Subgroup G) [(K.subgroupOf H).Normal] :
    (∀ x y : H ⧸ K.subgroupOf H, x * y = y * x) ↔ ⁅H, H⁆ ≤ K := by
  constructor
  · intro h
    rw [Subgroup.commutator_le]
    intro a ha b hb
    have hab := h (QuotientGroup.mk ⟨a, ha⟩) (QuotientGroup.mk ⟨b, hb⟩)
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem,
      Subgroup.mem_subgroupOf] at hab
    convert hab using 1
    simp [commutatorElement_def, div_eq_mul_inv, mul_assoc]
  · intro h x y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem,
      Subgroup.mem_subgroupOf]
    have hc := Subgroup.commutator_le.mp h a a.2 b b.2
    convert hc using 1
    simp [commutatorElement_def, div_eq_mul_inv, mul_assoc]

/-- **Proposition (The derived series decides), second part.** If
`G = G_0 ⊇ ... ⊇ G_n = {e}` is a subnormal series with abelian factors, then `G^{(i)} ⊆ G_i`
for every `i`. -/
@[book "prop:solv-derived-criterion"]
theorem derived_le_term (s : SubnormalSeries G) (hs : ∀ i (x y : s.factor i), x * y = y * x) :
    ∀ i, Subgroup.derivedSeries G i ≤ s.term i
  | 0 => by rw [Subgroup.derivedSeries_zero, s.term_zero]
  | i + 1 => by
    have := s.normal i
    rw [Subgroup.derivedSeries_succ]
    exact (Subgroup.commutator_mono (derived_le_term s hs i) (derived_le_term s hs i)).trans
      ((quotient_comm_iff _ _).mp (hs i))

/-- **Proposition (The derived series decides).** A group `G` is solvable exactly when it has a
subnormal series with abelian factors. With the definition of Mathlib, by `G^{(n)} = {e}` for
some `n`, this is the statement of the book. -/
@[book "prop:solv-derived-criterion"]
theorem isSolvable_iff_series :
    Group.IsSolvable G ↔ ∃ s : SubnormalSeries G, ∀ i (x y : s.factor i), x * y = y * x := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (Group.isSolvable_def G).mp h
    refine ⟨{ length := n
              term := Subgroup.derivedSeries G
              term_zero := Subgroup.derivedSeries_zero G
              term_length := hn
              term_succ_le := fun i => Subgroup.derivedSeries_antitone G (Nat.le_succ i)
              normal := fun i => inferInstance }, fun i => ?_⟩
    exact (quotient_comm_iff _ _).mpr (Subgroup.derivedSeries_succ G i).le
  · rintro ⟨s, hs⟩
    exact (Group.isSolvable_def G).mpr
      ⟨s.length, le_bot_iff.mp ((derived_le_term s hs s.length).trans s.term_length.le)⟩

/-- For `n ≥ 5` the symmetric group `S_n` is not solvable. -/
theorem perm_not_solvable {n : ℕ} (hn : 5 ≤ n) : ¬Group.IsSolvable (Equiv.Perm (Fin n)) := by
  apply Equiv.Perm.not_isSolvable (Fin n)
  rw [Cardinal.mk_fin]
  exact_mod_cast hn

/-- **Theorem (solvable symmetric groups).** The symmetric group `S_n` is solvable exactly when
`n ≤ 4`. For `n ≥ 5`, `S_n' = A_n` and `A_n' = A_n`.

In Lean: `S_n` is `Equiv.Perm (Fin n)` and `A_n` is `alternatingGroup (Fin n)`. For `n ≤ 4` the
group `A_n` is solvable, Mathlib's `alternatingGroup.isSolvable`, and it is the kernel of the
sign map to the commutative group `ℤˣ`, so `S_n` is solvable. The derived subgroups are
Mathlib's `alternatingGroup.commutator_perm_eq` and `commutator_alternatingGroup_eq_self`. -/
@[book "thm:solv-sn"]
theorem solv_sn (n : ℕ) :
    (Group.IsSolvable (Equiv.Perm (Fin n)) ↔ n ≤ 4) ∧
    (5 ≤ n → commutator (Equiv.Perm (Fin n)) = alternatingGroup (Fin n) ∧
      ⁅alternatingGroup (Fin n), alternatingGroup (Fin n)⁆ = alternatingGroup (Fin n)) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h5 => ?_⟩
  · by_contra hn
    exact perm_not_solvable (by omega) h
  · have : Group.IsSolvable (alternatingGroup (Fin n)) :=
      alternatingGroup.isSolvable (by simpa using h)
    exact Group.isSolvable_of_ker_le_range (alternatingGroup (Fin n)).subtype Equiv.Perm.sign
      fun x hx => ⟨⟨x, hx⟩, rfl⟩
  · have h5' : 5 ≤ Nat.card (Fin n) := by simpa using h5
    exact ⟨alternatingGroup.commutator_perm_eq h5', commutator_alternatingGroup_eq_self h5'⟩

/-- **Theorem (Closure properties).** Let `H` be a subgroup of `G` and `N` a normal subgroup of
`G`. If `G` is solvable, then `H` and `G/N` are solvable. If `N` and `G/N` are solvable, then `G`
is solvable. -/
@[book "thm:solv-closure"]
theorem solvable_closure (H N : Subgroup G) [N.Normal] :
    (Group.IsSolvable G → Group.IsSolvable H) ∧
      (Group.IsSolvable G → Group.IsSolvable (G ⧸ N)) ∧
        (Group.IsSolvable N → Group.IsSolvable (G ⧸ N) → Group.IsSolvable G) :=
  ⟨fun _ => inferInstance, fun _ => inferInstance,
    fun _ _ => Group.isSolvable_of_subgroup_quotient N⟩

/-- **Corollary (Products).** The direct product `H × K` is solvable exactly when `H` and `K` are
solvable. -/
@[book "cor:solv-product"]
theorem prod_solvable_iff (H K : Type*) [Group H] [Group K] :
    Group.IsSolvable (H × K) ↔ Group.IsSolvable H ∧ Group.IsSolvable K := by
  constructor
  · intro _
    exact ⟨Group.isSolvable_of_surjective (f := MonoidHom.fst H K) fun x => ⟨(x, 1), rfl⟩,
      Group.isSolvable_of_surjective (f := MonoidHom.snd H K) fun x => ⟨(1, x), rfl⟩⟩
  · rintro ⟨_, _⟩
    infer_instance

/-- **Corollary (Products).** Every semidirect product `N ⋊_φ H` of two solvable groups `N` and
`H` is solvable. -/
@[book "cor:solv-product"]
theorem semidirect_solvable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)
    [Group.IsSolvable N] [Group.IsSolvable H] : Group.IsSolvable (N ⋊[φ] H) :=
  Group.isSolvable_of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom
    SemidirectProduct.range_inl_eq_ker_rightHom.ge

/-- **Lemma (Solvable simple groups).** A solvable simple group is cyclic of prime order: its
order is a prime, and a group of prime order is cyclic. -/
@[book "lem:solv-simple"]
theorem simple_solvable_prime_card [IsSimpleGroup G] [Group.IsSolvable G] :
    (Nat.card G).Prime := by
  have hc : ∀ a b : G, a * b = b * a := IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance
  have : IsMulCommutative G := ⟨⟨hc⟩⟩
  exact Group.is_simple_iff_prime_card.mp inferInstance

end Solvable

section Nilpotent

variable (G : Type*) [Group G]

/-- **Definition (Central series).** A central series of `G` is a chain
`G = G_0 ⊇ G_1 ⊇ ... ⊇ G_n = {e}` with `[G_i, G] ⊆ G_{i+1}` for each `i`. Mathlib calls the
condition without the end `Subgroup.IsDescendingCentralSeries`. -/
@[book "def:solv-central-series"]
def IsCentralSeries (H : ℕ → Subgroup G) (n : ℕ) : Prop :=
  Subgroup.IsDescendingCentralSeries H ∧ H n = ⊥

/-- **Definition (Nilpotent group).** A group `G` is nilpotent when it has a central series. In
Mathlib this is `Group.IsNilpotent G`; see `isNilpotent_iff_centralSeries`. -/
@[book "def:solv-nilpotent"]
abbrev IsNilpotentGroup : Prop :=
  Group.IsNilpotent G

/-- **Definition (Lower central series).** Put `γ_1(G) = G` and `γ_{i+1}(G) = [G, γ_i(G)]`. In
Mathlib the series starts at index `0`: `γ_{i+1}(G)` is `Subgroup.lowerCentralSeries ⊤ i`. -/
@[book "def:solv-lower-central"]
abbrev lowerCentral (i : ℕ) : Subgroup G :=
  Subgroup.lowerCentralSeries ⊤ i

/-- **Definition (Upper central series).** Put `Z_0 = {e}` and
`Z_{i+1} = {x ∈ G : [x, y] ∈ Z_i for all y ∈ G}`. In Mathlib this is
`Subgroup.upperCentralSeries G`. -/
@[book "def:solv-upper-central"]
abbrev upperCentral (i : ℕ) : Subgroup G :=
  Subgroup.upperCentralSeries G i

/-- **Definition (Nilpotency class).** The nilpotency class of a nilpotent group `G` is the
smallest `c ≥ 0` with `γ_{c+1} = {e}`, or equally with `Z_c = G`. In Mathlib this is
`Group.nilpotencyClass G`. -/
@[book "def:solv-class"]
noncomputable abbrev nilpotencyClass : ℕ :=
  Group.nilpotencyClass G

variable {G}

/-- A group is nilpotent exactly when it has a central series. -/
theorem isNilpotent_iff_centralSeries :
    Group.IsNilpotent G ↔ ∃ (H : ℕ → Subgroup G) (n : ℕ), IsCentralSeries G H n := by
  rw [Subgroup.nilpotent_iff_finite_descending_central_series]
  constructor
  · rintro ⟨n, H, hH, hn⟩
    exact ⟨H, n, hH, hn⟩
  · rintro ⟨H, n, hH, hn⟩
    exact ⟨n, H, hH, hn⟩

/-- **Proposition (Nilpotent groups are solvable).** Every nilpotent group is solvable. -/
@[book "prop:solv-nilpotent-solvable"]
theorem nilpotent_solvable [Group.IsNilpotent G] : Group.IsSolvable G :=
  inferInstance

/-- **Proposition (The two series and any central series), first part.** For a central series
`G = G_0 ⊇ G_1 ⊇ ...`, we have `γ_{i+1} ⊆ G_i` for every `i`. -/
@[book "prop:solv-lower-upper"]
theorem lower_le_central {H : ℕ → Subgroup G} (hH : Subgroup.IsDescendingCentralSeries H)
    (i : ℕ) : Subgroup.lowerCentralSeries ⊤ i ≤ H i :=
  Subgroup.descending_central_series_ge_lower H hH i

/-- **Proposition (The two series and any central series), second part.** For a central series
`G = G_0 ⊇ ... ⊇ G_n = {e}`, we have `G_{n-i} ⊆ Z_i` for every `i`. -/
@[book "prop:solv-lower-upper"]
theorem central_le_upper {H : ℕ → Subgroup G} {n : ℕ} (hH : IsCentralSeries G H n) (i : ℕ) :
    H (n - i) ≤ Subgroup.upperCentralSeries G i :=
  Subgroup.ascending_central_series_le_upper _
    (Subgroup.is_ascending_rev_series_of_is_descending (hn := hH.2) (hdesc := hH.1)) i

/-- **Proposition (The two series and any central series), third part.** For each `c ≥ 0`,
`γ_{c+1} = {e}` exactly when `Z_c = G`. -/
@[book "prop:solv-lower-upper"]
theorem lower_eq_bot_iff_upper_eq_top (c : ℕ) :
    Subgroup.lowerCentralSeries (⊤ : Subgroup G) c = ⊥ ↔ Subgroup.upperCentralSeries G c = ⊤ :=
  Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top

/-- **Proposition (p-groups are nilpotent).** Every finite `p`-group is nilpotent. -/
@[book "prop:solv-p-group-nilpotent"]
theorem p_group_nilpotent [Finite G] {p : ℕ} [Fact p.Prime] (h : IsPGroup p G) :
    Group.IsNilpotent G :=
  h.isNilpotent

/-- **Proposition (Normalizers grow).** Let `G` be a nilpotent group, and let `H` be a subgroup of
`G` with `H ≠ G`. Then `H ⊊ N_G(H)`. -/
@[book "prop:solv-normalizers-grow"]
theorem normalizer_grows [Group.IsNilpotent G] (H : Subgroup G) (hH : H ≠ ⊤) :
    H < Subgroup.normalizer (H : Set G) :=
  Group.normalizerCondition_of_isNilpotent H (lt_top_iff_ne_top.mpr hH)

/-- **Theorem (Finite nilpotent groups).** For a finite group `G` the following are equivalent:
`G` is nilpotent; every subgroup `H ≠ G` satisfies `H ⊊ N_G(H)`; every Sylow subgroup is normal;
`G` is the product of its Sylow subgroups. Mathlib adds a fifth equivalent condition, that every
maximal subgroup is normal. -/
@[book "thm:solv-finite-nilpotent"]
theorem finite_nilpotent_tfae [Finite G] :
    List.TFAE
      [Group.IsNilpotent G, NormalizerCondition G, ∀ H : Subgroup G, IsCoatom H → H.Normal,
        ∀ (p : ℕ) (_hp : Fact p.Prime) (P : Sylow p G), (P : Subgroup G).Normal,
        Nonempty
          ((∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p G, (P : Subgroup G)) ≃* G)] :=
  Group.isNilpotent_of_finite_tfae

/-- **Corollary (Elements of coprime orders).** In a nilpotent group, two elements whose orders
are coprime commute. -/
@[book "cor:solv-coprime-commute"]
theorem coprime_commute [Group.IsNilpotent G] {x y : G} (h : (orderOf x).Coprime (orderOf y)) :
    Commute x y :=
  Group.IsNilpotent.commute_of_orderOf_coprime h

end Nilpotent

end Math3.A3
