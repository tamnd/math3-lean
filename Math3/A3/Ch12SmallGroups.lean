/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.SetTheory.Cardinal.Finite
import Math3.A3.Ch05Sylow
import Math3.A3.Ch11FreeGroups

/-!
# A3 Chapter 12: Groups of Small Order

This module states and proves results of Chapter 12 of the volume A3 Groups. It uses the names of
Mathlib: `isCyclic_of_prime_card` and `zmodCyclicMulEquiv` for groups of prime order,
`IsPGroup.isMulCommutative_of_card_eq_prime_sq` for groups of order `p^2`, `QuaternionGroup 3`
for the dicyclic group of order 12, and `Equiv.Perm.eq_alternatingGroup_of_index_eq_two` for the
subgroups of index 2 in `S_n`.

The module does not state the full classifications: `prop:cls-2p`, part 2 of `thm:cls-pq`,
`thm:cls-order-eight`, `thm:cls-order-twelve`, the table `thm:cls-table`, `prop:cls-profiles-differ`
and `prop:cls-p-cubed`. Of `prop:cls-prime` it proves the isomorphism with `ℤ/p` but not the order
profile. Of `prop:cls-p-squared` it proves that the group is abelian, and that it is cyclic or
has exponent `p`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A3

variable {G : Type*} [Group G]

variable (G) in
/-- **Definition (Order profile).** The order profile of a finite group `G` sends each integer
`d ≥ 1` to the number of elements of order `d` in `G`. -/
@[book "def:cls-order-profile"]
noncomputable def orderProfile (d : ℕ) : ℕ :=
  Nat.card {g : G // orderOf g = d}

/-- **Proposition (Groups of prime order).** Let `p` be a prime. Every group of order `p` is
isomorphic to `ℤ/p`, written multiplicatively. Its order profile is `1:1  p:(p-1)`.

Partial: The isomorphism with `ℤ/p` is proved. The order profile is left out. -/
@[book "prop:cls-prime"]
theorem prime_order_iso {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p) :
    Nonempty (G ≃* Multiplicative (ZMod p)) := by
  subst hG
  exact ⟨(zmodCyclicMulEquiv (isCyclic_of_prime_card rfl)).symm⟩

/-- Let `p` be a prime and `|G| = p^2`. Then `G` is abelian, and either `G` is cyclic or every
element has `g^p = e`. -/
theorem p_squared {p : ℕ} [hp : Fact p.Prime] (hG : Nat.card G = p ^ 2) :
    (∀ a b : G, a * b = b * a) ∧ (IsCyclic G ∨ ∀ g : G, g ^ p = 1) := by
  refine ⟨fun a b => (IsPGroup.isMulCommutative_of_card_eq_prime_sq hG).is_comm.comm a b, ?_⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero 2 hp.out.ne_zero)
  by_cases h : ∃ g : G, orderOf g = p ^ 2
  · obtain ⟨g, hg⟩ := h
    exact Or.inl (isCyclic_of_orderOf_eq_card g (hg.trans hG.symm))
  · push Not at h
    refine Or.inr fun g => ?_
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp.out).mp (hG ▸ orderOf_dvd_natCard g)
    have hk1 : k ≤ 1 := by
      by_contra hc
      exact h g (by rw [hk', show k = 2 by omega])
    rw [← orderOf_dvd_iff_pow_eq_one, hk']
    exact (pow_dvd_pow p hk1).trans (pow_one p).dvd

/-- **Theorem (Groups of order pq).** Let `p < q` be primes. (1) If `p ∤ q - 1`, every group of
order `pq` is cyclic. (2) If `p ∣ q - 1`, there are exactly two groups of order `pq` up to
isomorphism, `ℤ/pq` and a semidirect product `ℤ/q ⋊ ℤ/p`, and the second is not abelian.

Partial: Item 1 is proved. Item 2 is not proved: it says that when `p ∣ q - 1` there are exactly
two groups of order `pq` up to isomorphism, `ℤ/pq` and a semidirect product `ℤ/q ⋊ ℤ/p` that is
not abelian. -/
@[book "thm:cls-pq"]
theorem pq_cyclic {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p < q) (hdvd : ¬p ∣ q - 1)
    (hG : Nat.card G = p * q) : IsCyclic G :=
  order_pq_cyclic hpq hdvd hG

/-- **Definition (Dicyclic group).** The dicyclic group `Dic_3 = ℤ/3 ⋊ ℤ/4` of order 12. Mathlib
models it as `QuaternionGroup 3`: the element `a 2` has order 3, the element `xa 0` has order 4,
and `xa 0` inverts `a 2` by conjugation. -/
@[book "def:cls-dicyclic"]
abbrev Dic3 : Type :=
  QuaternionGroup 3

/-- The dicyclic group `Dic_3` has 12 elements. -/
theorem card_dic3 : Nat.card Dic3 = 12 := by
  rw [Nat.card_eq_fintype_card]
  exact QuaternionGroup.card

/-- **Lemma (The subgroup of order 12 in S4).** The only subgroup of order 12 in `S_4` is
`A_4`. -/
@[book "lem:cls-s4-twelve"]
theorem s4_twelve (H : Subgroup (Equiv.Perm (Fin 4))) (hH : Nat.card H = 12) :
    H = alternatingGroup (Fin 4) := by
  apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
  have h : 12 * H.index = 24 := by
    rw [← hH, H.card_mul_index, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  omega

end Math3.A3
