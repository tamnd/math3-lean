/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Math3.A3.Ch06SymmetricAlternating

/-!
# A3 Chapter 7: Products

This module states and proves the results of Chapter 7 of the volume A3 Groups. It uses the
names of Mathlib: `G × H` for the direct product, `Prod.orderOf` for the order of a pair,
`AddGroup.isAddCyclic_prod_iff` and `ZMod.chineseRemainder` for products of cyclic groups,
`Subgroup.IsComplement'` for complements, `SemidirectProduct` (written `N ⋊[φ] H`) for the
semidirect product, `SemidirectProduct.mulEquivSubgroup` for a group with a complement,
`SemidirectProduct.congr` for isomorphic twists, `QuaternionGroup 2` for `Q_8`, and
`Subgroup.exists_right_complement'_of_coprime` for the Schur-Zassenhaus theorem.

Four results are not stated: `prop:sdp-hexagon` and `prop:sdp-dihedral` need an explicit
isomorphism with the dihedral group, `prop:sdp-order-pq` is a classification up to isomorphism,
and of `prop:sdp-hyperoctahedral-order` the module proves only the order `|Z/2 ≀ S_n| = 2^n n!`,
not the link with the matrices that keep the cube.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A3

open scoped Pointwise

section Direct

/-- **Definition (Direct product).** The direct product `G × H` is the set of the pairs with
the product taken in each place. In Mathlib it is the type `G × H`. -/
@[book "def:sdp-direct-product"]
abbrev DirectProduct (G H : Type*) [Group G] [Group H] : Type _ :=
  G × H

/-- **Proposition (The order of a pair).** The order of `(g, h)` in `G × H` is the lcm of the
orders of `g` and `h`. -/
@[book "prop:sdp-order-lcm"]
theorem orderOf_pair {G H : Type*} [Group G] [Group H] (g : G) (h : H) :
    orderOf (g, h) = Nat.lcm (orderOf g) (orderOf h) :=
  Prod.orderOf (g, h)

/-- **Theorem (Products of cyclic groups).** The group `Z/m × Z/n` is cyclic exactly when
`gcd(m, n) = 1`. In that case `k ↦ (k mod m, k mod n)` is an isomorphism `Z/mn → Z/m × Z/n`.

Partial: The theorem gives an isomorphism `Z/mn ≅ Z/m × Z/n` when `gcd(m, n) = 1`, but it does
not state that the isomorphism is the map `k ↦ (k mod m, k mod n)`. -/
@[book "thm:sdp-crt"]
theorem zmod_prod_isAddCyclic_iff (m n : ℕ) :
    (IsAddCyclic (ZMod m × ZMod n) ↔ m.Coprime n) ∧
      (m.Coprime n → Nonempty (ZMod (m * n) ≃+ ZMod m × ZMod n)) := by
  refine ⟨?_, fun h => ⟨(ZMod.chineseRemainder h).toAddEquiv⟩⟩
  rw [AddGroup.isAddCyclic_prod_iff, Nat.card_zmod, Nat.card_zmod]
  exact ⟨fun h => h.2.2, fun h => ⟨inferInstance, inferInstance, h⟩⟩

/-- **Corollary (Units of a product).** If `gcd(m, n) = 1`, then `U(mn) ≅ U(m) × U(n)`, by
`k ↦ (k mod m, k mod n)`. In particular `φ(mn) = φ(m) φ(n)`.

Partial: The theorem gives an isomorphism `U(mn) ≅ U(m) × U(n)` and the product rule for `φ`, but
it does not state that the isomorphism is the map `k ↦ (k mod m, k mod n)`. -/
@[book "cor:sdp-units-crt"]
theorem units_zmod_mul {m n : ℕ} (h : m.Coprime n) :
    Nonempty ((ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ) ∧
      Nat.totient (m * n) = Nat.totient m * Nat.totient n :=
  ⟨⟨(Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits⟩,
    Nat.totient_mul h⟩

variable {G : Type*} [Group G]

/-- **Definition (Internal direct product).** `G` is the internal direct product of `H` and
`K` when `H` and `K` are normal, `H ∩ K = {e}` and `HK = G`. -/
@[book "def:sdp-internal-direct"]
def IsInternalDirect (H K : Subgroup G) : Prop :=
  H.Normal ∧ K.Normal ∧ H ⊓ K = ⊥ ∧ (H : Set G) * (K : Set G) = Set.univ

/-- **Lemma (Normal subgroups that meet only in the identity).** If `H` and `K` are normal and
`H ∩ K = {e}`, then `hk = kh` for all `h ∈ H` and `k ∈ K`. -/
@[book "lem:sdp-commute"]
theorem commute_of_normal_of_inf_eq_bot {H K : Subgroup G} [hH : H.Normal] [hK : K.Normal]
    (hHK : H ⊓ K = ⊥) {h k : G} (hh : h ∈ H) (hk : k ∈ K) : Commute h k :=
  Subgroup.commute_of_normal_of_disjoint H K hH hK (disjoint_iff.mpr hHK) h k hh hk

/-- **Theorem (Internal and external direct products).** If `G` is the internal direct product
of `H` and `K`, then `(h, k) ↦ hk` is an isomorphism `H × K → G`, and every element of `G` is a
product `hk` in exactly one way. -/
@[book "thm:sdp-internal-direct"]
theorem internal_direct {H K : Subgroup G} (h : IsInternalDirect H K) :
    (∃ f : H × K ≃* G, ∀ x, f x = x.1 * x.2) ∧ ∀ g : G, ∃! x : H × K, (x.1 : G) * x.2 = g := by
  obtain ⟨hH, hK, hd, hm⟩ := h
  have hc : Subgroup.IsComplement' H K :=
    Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hd) hm
  have hb := (Subgroup.isComplement_iff_bijective H K).mp hc
  refine ⟨⟨MulEquiv.ofBijective (MonoidHom.noncommCoprod H.subtype K.subtype fun a b =>
    Subgroup.commute_of_normal_of_disjoint H K hH hK (disjoint_iff.mpr hd) a b a.2 b.2) hb,
    fun _ => rfl⟩, fun g => hb.existsUnique g⟩

end Direct

section Semidirect

variable {G : Type*} [Group G]

/-- **Definition (Complement).** A complement of a normal subgroup `N` is a subgroup `H` with
`N ∩ H = {e}` and `NH = G`. -/
@[book "def:sdp-complement"]
def IsComplementOf (N H : Subgroup G) : Prop :=
  N ⊓ H = ⊥ ∧ (N : Set G) * (H : Set G) = Set.univ

/-- A complement in the sense of the book is a complement in the sense of Mathlib. -/
theorem IsComplementOf.isComplement' {N H : Subgroup G} (h : IsComplementOf N H) :
    Subgroup.IsComplement' N H :=
  Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr h.1) h.2

/-- **Definition (Semidirect product).** For `φ : H → Aut(N)`, the semidirect product
`N ⋊_φ H` is the set `N × H` with `(n_1, h_1)(n_2, h_2) = (n_1 φ_{h_1}(n_2), h_1 h_2)`. In
Mathlib it is `SemidirectProduct N H φ`. -/
@[book "def:sdp-semidirect"]
abbrev Semidirect (N H : Type*) [Group N] [Group H] (φ : H →* MulAut N) : Type _ :=
  N ⋊[φ] H

variable {N H : Type*} [Group N] [Group H]

/-- **Theorem (The semidirect product is a group).** In `N ⋊_φ H`, the inverse of `(n, h)` is
`(φ_{h⁻¹}(n⁻¹), h⁻¹)`. The copy `N̂` of `N` is a normal subgroup, the copy `Ĥ` of `H` is a
complement of `N̂`, and conjugation by `(e, h)` acts on `N̂` by `φ_h`. -/
@[book "thm:sdp-semidirect-group"]
theorem semidirect_group (φ : H →* MulAut N) :
    (∀ x : N ⋊[φ] H, x⁻¹.left = φ x.right⁻¹ x.left⁻¹ ∧ x⁻¹.right = x.right⁻¹) ∧
      Function.Injective (SemidirectProduct.inl : N →* N ⋊[φ] H) ∧
      Function.Injective (SemidirectProduct.inr : H →* N ⋊[φ] H) ∧
      (SemidirectProduct.inl : N →* N ⋊[φ] H).range.Normal ∧
      Subgroup.IsComplement' (SemidirectProduct.inl : N →* N ⋊[φ] H).range
        (SemidirectProduct.inr : H →* N ⋊[φ] H).range ∧
      ∀ (h : H) (n : N), SemidirectProduct.inr h * SemidirectProduct.inl n *
        SemidirectProduct.inr h⁻¹ = (SemidirectProduct.inl (φ h n) : N ⋊[φ] H) := by
  refine ⟨fun x => ⟨SemidirectProduct.inv_left x, SemidirectProduct.inv_right x⟩,
    SemidirectProduct.inl_injective, SemidirectProduct.inr_injective, ?_, ?_,
    fun h n => (SemidirectProduct.inl_aut h n).symm⟩
  · rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  · refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [Subgroup.disjoint_def]
      rintro x ⟨n, rfl⟩ ⟨h, hh⟩
      have h1 : h = 1 := by simpa using congrArg SemidirectProduct.right hh
      rw [← hh, h1, map_one]
    · exact Set.eq_univ_iff_forall.mpr fun x => ⟨_, ⟨x.left, rfl⟩, _, ⟨x.right, rfl⟩,
        SemidirectProduct.inl_left_mul_inr_right x⟩

/-- **Theorem (Groups with a complement).** Let `N` be normal in `G` with a complement `H`, and
let `φ_h(n) = h n h⁻¹`. Then `(n, h) ↦ nh` is an isomorphism `N ⋊_φ H → G`. -/
@[book "thm:sdp-internal-semidirect"]
theorem internal_semidirect {N H : Subgroup G} [N.Normal] (h : Subgroup.IsComplement' N H) :
    ∃ φ : H →* MulAut N, (∀ (k : H) (n : N), (φ k n : G) = k * n * k⁻¹) ∧
      ∃ f : N ⋊[φ] H ≃* G, ∀ x, f x = x.left * x.right :=
  ⟨_, fun _ _ => rfl, SemidirectProduct.mulEquivSubgroup h, fun _ => rfl⟩

/-- **Proposition (Isomorphic twists).** Let `φ, ψ : H → Aut(N)`, and let `α ∈ Aut(H)` and
`β ∈ Aut(N)` satisfy `β ∘ φ_h = ψ_{α(h)} ∘ β` for all `h`. Then `(n, h) ↦ (β(n), α(h))` is an
isomorphism `N ⋊_φ H → N ⋊_ψ H`. -/
@[book "prop:sdp-isomorphic-twists"]
theorem isomorphic_twists {φ ψ : H →* MulAut N} (α : H ≃* H) (β : N ≃* N)
    (h : ∀ k : H, (φ k).trans β = β.trans (ψ (α k))) :
    ∃ F : N ⋊[φ] H ≃* N ⋊[ψ] H, ∀ x, F x = ⟨β x.left, α x.right⟩ :=
  ⟨SemidirectProduct.congr β α h, fun _ => rfl⟩

end Semidirect

section Extensions

variable {G : Type*} [Group G]

/-- **Definition (Extension).** A normal subgroup `N` of `G` makes `G` an extension of `N` by
`G/N`. The extension is split when `N` has a complement in `G`. -/
@[book "def:sdp-split"]
def IsSplitExtension (N : Subgroup G) : Prop :=
  N.Normal ∧ ∃ H : Subgroup G, IsComplementOf N H

/-- In `Q_8 = QuaternionGroup 2` the only element of order 2 is `-1 = a 2`. -/
theorem quaternion_sq_eq_one :
    ∀ g : QuaternionGroup 2, g ^ 2 = 1 → g = 1 ∨ g = QuaternionGroup.a 2 := by
  decide

/-- **Proposition (The quaternion group does not split).** Every subgroup of `Q_8` other than
`{1}` contains `-1`. -/
@[book "prop:sdp-q8-non-split"]
theorem quaternion_mem_of_ne_bot {H : Subgroup (QuaternionGroup 2)} (hH : H ≠ ⊥) :
    QuaternionGroup.a 2 ∈ H := by
  have hcard : Nat.card H ∣ 2 ^ 3 := by
    have := Subgroup.card_subgroup_dvd_card H
    rwa [Nat.card_eq_fintype_card (α := QuaternionGroup 2), QuaternionGroup.card] at this
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hcard
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hH (Subgroup.eq_bot_of_card_eq H hk)
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 (hk ▸ dvd_pow_self 2 hk0)
  have h1 : g ^ 2 = 1 := by rw [← pow_orderOf_eq_one g, hg]
  have hne : g ≠ 1 := by
    rintro rfl
    exact absurd (orderOf_one.symm.trans hg) (by decide)
  have h2 : (g : QuaternionGroup 2) ^ 2 = 1 := by rw [← Subgroup.coe_pow, h1, Subgroup.coe_one]
  rcases quaternion_sq_eq_one _ h2 with h3 | h3
  · exact absurd (Subtype.ext h3) hne
  · exact h3 ▸ g.2

/-- **Proposition (The quaternion group does not split), second part.** Two subgroups of `Q_8`
other than `{1}` meet in more than `{1}`, so `Q_8` is not a semidirect product of two such
subgroups. -/
@[book "prop:sdp-q8-non-split"]
theorem quaternion_inf_ne_bot {N H : Subgroup (QuaternionGroup 2)} (hN : N ≠ ⊥) (hH : H ≠ ⊥) :
    N ⊓ H ≠ ⊥ := by
  intro h
  have hmem : QuaternionGroup.a 2 ∈ N ⊓ H :=
    Subgroup.mem_inf.mpr ⟨quaternion_mem_of_ne_bot hN, quaternion_mem_of_ne_bot hH⟩
  rw [h, Subgroup.mem_bot] at hmem
  exact absurd hmem (by decide)

/-- **Theorem (Schur-Zassenhaus theorem).** If `N` is a normal subgroup of a finite group `G`
with `gcd(|N|, [G : N]) = 1`, then `N` has a complement in `G`. -/
@[book "thm:sdp-schur-zassenhaus"]
theorem schur_zassenhaus {N : Subgroup G} [N.Normal] (hN : (Nat.card N).Coprime N.index) :
    ∃ H : Subgroup G, Subgroup.IsComplement' N H :=
  Subgroup.exists_right_complement'_of_coprime hN

end Extensions

section Wreath

/-- The action of `S_n` on `G^n` that moves the entries: `(σ t)_i = t_{σ⁻¹(i)}`. -/
def shuffle (n : ℕ) (G : Type*) [Group G] : Equiv.Perm (Fin n) →* MulAut (Fin n → G) where
  toFun σ :=
    { toFun := fun t i => t (σ⁻¹ i)
      invFun := fun t i => t (σ i)
      left_inv := fun t => by
        funext i
        simp
      right_inv := fun t => by
        funext i
        simp
      map_mul' := fun _ _ => rfl }
  map_one' := by
    ext t i
    rfl
  map_mul' := fun _ _ => by
    ext t i
    rfl

/-- **Definition (Wreath product).** For a group `G` and `H ≤ S_n`, the wreath product
`G ≀ H = G^n ⋊_φ H`, where `H` acts on `G^n` by moving the entries. -/
@[book "def:sdp-wreath"]
abbrev Wreath (G : Type*) [Group G] (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) : Type _ :=
  (Fin n → G) ⋊[(shuffle n G).comp H.subtype] H

/-- The wreath product `G ≀ H` has `|G|^n |H|` elements. -/
theorem card_wreath (G : Type*) [Group G] (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) :
    Nat.card (Wreath G n H) = Nat.card G ^ n * Nat.card H := by
  rw [SemidirectProduct.card, Nat.card_fun, Nat.card_fin]

/-- The wreath product `Z/2 ≀ S_n` has `2^n n!` elements. -/
theorem card_hyperoctahedral (n : ℕ) :
    Nat.card (Wreath (Multiplicative (ZMod 2)) n ⊤) = 2 ^ n * n.factorial := by
  rw [card_wreath, Subgroup.card_top, Nat.card_perm, Nat.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]

end Wreath

end Math3.A3
