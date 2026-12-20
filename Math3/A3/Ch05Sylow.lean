/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Math3.A3.Ch04GroupActions

/-!
# A3 Chapter 5: The Sylow Theorems

This module states and proves the results of Chapter 5 of the volume A3 Groups. It uses the
names of Mathlib: `Sylow p G` for the Sylow `p`-subgroups of `G`, `Sylow.card_eq_multiplicity`
for their order, `Sylow.exists_subgroup_card_pow_prime` and `IsPGroup.exists_le_sylow` for
existence, `MulAction.exists_smul_eq` for the conjugacy of two Sylow subgroups,
`card_sylow_modEq_one` and `Sylow.card_eq_index_normalizer` for the third theorem,
`Sylow.normalizer_sup_eq_top` for the Frattini argument, `Sylow.normalizer_normalizer` for the
normalizer of a normalizer, and `Matrix.card_GL_field` for the order of `GL_n(F_p)`.

In Mathlib a Sylow `p`-subgroup is a maximal `p`-subgroup. For a finite group of order `p^k m`
with `p ∤ m` the module proves that these are the subgroups of order `p^k`, which is the
definition of the book.

Two results are not stated. The count `|U_n(F_p)| = p^{n(n-1)/2}` in `prop:syl-unitriangular`
needs a bijection between the unitriangular matrices and their entries above the diagonal, and
`prop:syl-not-simple` is a case analysis over the orders below 60. The module defines the
unitriangular group and proves that it is a subgroup of `GL_n(F)`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A3

open scoped Pointwise

variable {G : Type*} [Group G]

/-- If `n = p^k m` with `p` prime and `p ∤ m`, then the exponent of `p` in `n` is `k`. -/
theorem factorization_eq_of_eq_pow_mul {p k m n : ℕ} (hp : p.Prime) (hn : n = p ^ k * m)
    (hpm : ¬p ∣ m) : n.factorization p = k := by
  have hm : m ≠ 0 := by
    rintro rfl
    exact hpm (dvd_zero p)
  rw [hn, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm, Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpm,
    add_zero]

/-- **Definition (Sylow subgroup).** Let `|G| = p^k m` with `p ∤ m`. A Sylow `p`-subgroup of `G`
is a subgroup of order `p^k`, and `Syl_p(G)` is the set of the Sylow `p`-subgroups. In Mathlib it
is the type `Sylow p G` of the maximal `p`-subgroups. -/
@[book "def:syl-sylow-subgroup"]
abbrev SylowSubgroup (p : ℕ) (G : Type*) [Group G] : Type _ :=
  Sylow p G

/-- A Sylow subgroup in the sense of Mathlib has order `p^k`. -/
theorem card_sylow [Finite G] {p : ℕ} [Fact p.Prime] {k m : ℕ} (hG : Nat.card G = p ^ k * m)
    (hpm : ¬p ∣ m) (P : Sylow p G) : Nat.card (P : Subgroup G) = p ^ k := by
  have h := P.card_eq_multiplicity
  rw [factorization_eq_of_eq_pow_mul Fact.out hG hpm] at h
  exact h

/-- A subgroup of order `p^k` is a Sylow subgroup in the sense of
Mathlib. -/
theorem exists_sylow_of_card [Finite G] {p : ℕ} [Fact p.Prime] {k m : ℕ}
    (hG : Nat.card G = p ^ k * m) (hpm : ¬p ∣ m) (H : Subgroup G) (hH : Nat.card H = p ^ k) :
    ∃ P : Sylow p G, (P : Subgroup G) = H :=
  ⟨Sylow.ofCard H (by rw [hH, factorization_eq_of_eq_pow_mul Fact.out hG hpm]), rfl⟩

/-- **Definition (The number of Sylow subgroups).** The number of Sylow `p`-subgroups of `G` is
`n_p = |Syl_p(G)|`. -/
@[book "def:syl-number"]
noncomputable abbrev sylowNumber (p : ℕ) (G : Type*) [Group G] : ℕ :=
  Nat.card (Sylow p G)

/-- **Lemma (A binomial coefficient modulo p).** Let `p` be a prime, and let `k ≥ 0` and
`m ≥ 1`. Then `C(p^k m, p^k) ≡ m (mod p)`. The proof uses Lucas's theorem in Mathlib,
`Choose.choose_modEq_choose_mod_mul_choose_div_nat`. -/
@[book "lem:syl-binomial-mod-p"]
theorem binomial_mod_p {p : ℕ} [Fact p.Prime] (k m : ℕ) :
    (p ^ k * m).choose (p ^ k) ≡ m [MOD p] := by
  induction k with
  | zero =>
    change (p ^ 0 * m).choose (p ^ 0) % p = m % p
    rw [pow_zero, one_mul, Nat.choose_one_right]
  | succ k ih =>
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have h1 : p ^ (k + 1) * m % p = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self p k.succ_ne_zero) m)
    have h2 : p ^ (k + 1) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self p k.succ_ne_zero)
    have h3 : p ^ (k + 1) * m / p = p ^ k * m := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp]
    have h4 : p ^ (k + 1) / p = p ^ k := by
      rw [pow_succ', Nat.mul_div_cancel_left _ hp]
    refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
    rw [h1, h2, h3, h4, Nat.choose_zero_right, one_mul]
    exact ih

/-- **Theorem (The first Sylow theorem).** Let `G` be a finite group and `p` a prime, with
`|G| = p^k m` and `p ∤ m`. Then `G` has a subgroup of order `p^k`. -/
@[book "thm:syl-first"]
theorem sylow_first [Finite G] {p : ℕ} [Fact p.Prime] {k m : ℕ} (hG : Nat.card G = p ^ k * m)
    (hpm : ¬p ∣ m) : ∃ H : Subgroup G, Nat.card H = p ^ k := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  exact ⟨P, card_sylow hG hpm P⟩

/-- **Theorem (The second Sylow theorem).** Let `G` be a finite group, `P` a Sylow `p`-subgroup
of `G` and `Q` a `p`-subgroup of `G`. Then `Q ⊆ gPg⁻¹` for some `g ∈ G`. Here `g • P` is the
conjugate `gPg⁻¹`, see `Sylow.coe_subgroup_smul`. -/
@[book "thm:syl-second"]
theorem sylow_second [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) {Q : Subgroup G}
    (hQ : IsPGroup p Q) : ∃ g : G, Q ≤ ((g • P : Sylow p G) : Subgroup G) := by
  obtain ⟨R, hR⟩ := hQ.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P R
  exact ⟨g, by rw [hg]; exact hR⟩

/-- **Theorem (The second Sylow theorem).** Any two Sylow `p`-subgroups of `G` are conjugate. -/
@[book "thm:syl-second"]
theorem sylow_conjugate [Finite G] {p : ℕ} [Fact p.Prime] (P Q : Sylow p G) :
    ∃ g : G, g • P = Q :=
  MulAction.exists_smul_eq G P Q

/-- **Theorem (The third Sylow theorem).** Let `G` be a finite group with `|G| = p^k m` and
`p ∤ m`, and let `P` be a Sylow `p`-subgroup. Then `n_p = [G : N_G(P)]`, `n_p` divides `m`, and
`n_p ≡ 1 (mod p)`. -/
@[book "thm:syl-third"]
theorem sylow_third [Finite G] {p : ℕ} [Fact p.Prime] {k m : ℕ} (hG : Nat.card G = p ^ k * m)
    (hpm : ¬p ∣ m) (P : Sylow p G) :
    sylowNumber p G = (Subgroup.normalizer (P : Set G)).index ∧ sylowNumber p G ∣ m ∧
      sylowNumber p G ≡ 1 [MOD p] := by
  have hi : (P : Subgroup G).index = m := by
    have h := (P : Subgroup G).card_mul_index
    rw [card_sylow hG hpm P, hG] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos k) h
  refine ⟨P.card_eq_index_normalizer, ?_, card_sylow_modEq_one p G⟩
  rw [← hi]
  exact P.card_dvd_index

/-- **Corollary (A normal Sylow subgroup).** Let `P` be a Sylow `p`-subgroup of `G`. Then
`n_p = 1` exactly when `P` is normal in `G`. -/
@[book "cor:syl-normal-iff-unique"]
theorem sylow_normal_iff_unique [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    sylowNumber p G = 1 ↔ (P : Subgroup G).Normal := by
  constructor
  · intro h
    have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp h).1
    exact P.normal_of_subsingleton
  · intro h
    have := P.unique_of_normal h
    exact Nat.card_unique

/-- **Proposition (Groups of order pq).** Let `p < q` be primes with `p ∤ q - 1`. Every group of
order `pq` is cyclic. -/
@[book "prop:syl-order-pq-cyclic"]
theorem order_pq_cyclic {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p < q)
    (hdvd : ¬p ∣ q - 1) (hG : Nat.card G = p * q) : IsCyclic G := by
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hG]; exact (Nat.mul_pos hp.out.pos hq.out.pos).ne')
  have hne : p ≠ q := hpq.ne
  have hnp : ¬p ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)
  have hnq : ¬q ∣ p := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp h).symm
  have hGp : Nat.card G = p ^ 1 * q := by rw [hG, pow_one]
  have hGq : Nat.card G = q ^ 1 * p := by rw [hG, pow_one, mul_comm]
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
  obtain ⟨_, hP2, hP3⟩ := sylow_third hGp hnp P
  obtain ⟨_, hQ2, hQ3⟩ := sylow_third hGq hnq Q
  have hnQ : sylowNumber q G = 1 := by
    rcases (Nat.dvd_prime hp.out).mp hQ2 with h | h
    · exact h
    · rw [h, Nat.ModEq, Nat.mod_eq_of_lt hpq, Nat.mod_eq_of_lt hq.out.one_lt] at hQ3
      exact absurd hQ3 hp.out.one_lt.ne'
  have hnP : sylowNumber p G = 1 := by
    rcases (Nat.dvd_prime hq.out).mp hP2 with h | h
    · exact h
    · rw [h] at hP3
      exact absurd ((Nat.modEq_iff_dvd' hq.out.one_lt.le).mp hP3.symm) hdvd
  have hPn := (sylow_normal_iff_unique P).mp hnP
  have hQn := (sylow_normal_iff_unique Q).mp hnQ
  have hcop : p.Coprime q := (Nat.coprime_primes hp.out hq.out).mpr hne
  have hdis : Disjoint (P : Subgroup G) Q := P.isPGroup.disjoint_of_coprime Q.isPGroup hcop
  have hcP : Nat.card (P : Subgroup G) = p := by rw [card_sylow hGp hnp P, pow_one]
  have hcQ : Nat.card (Q : Subgroup G) = q := by rw [card_sylow hGq hnq Q, pow_one]
  obtain ⟨x, hx⟩ :=
    isCyclic_iff_exists_orderOf_eq_natCard.mp (isCyclic_of_prime_card (α := (P : Subgroup G)) hcP)
  obtain ⟨y, hy⟩ :=
    isCyclic_iff_exists_orderOf_eq_natCard.mp (isCyclic_of_prime_card (α := (Q : Subgroup G)) hcQ)
  have hx' : orderOf (x : G) = p := by rw [Subgroup.orderOf_coe, hx, hcP]
  have hy' : orderOf (y : G) = q := by rw [Subgroup.orderOf_coe, hy, hcQ]
  have hc : Commute (x : G) y :=
    Subgroup.commute_of_normal_of_disjoint _ _ hPn hQn hdis _ _ x.2 y.2
  refine isCyclic_of_orderOf_eq_card ((x : G) * y) ?_
  rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx', hy']; exact hcop), hx', hy', hG]

/-- **Proposition (The order of the general linear group).** For a prime `p` and `n ≥ 1`,
`|GL_n(F_p)| = (p^n - 1)(p^n - p)(p^n - p^2) ⋯ (p^n - p^{n-1})`. This is `Matrix.card_GL_field`
in Mathlib, for any finite field. -/
@[book "prop:syl-gl-order"]
theorem card_GL (p n : ℕ) [Fact p.Prime] :
    Nat.card (GL (Fin n) (ZMod p)) = ∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) := by
  rw [Matrix.card_GL_field, ZMod.card]

/-- An `n × n` matrix is upper unitriangular when its entries below the diagonal are `0` and its
entries on the diagonal are `1`. In Mathlib, `A.BlockTriangular id` says that the entries below
the diagonal are `0`. -/
def IsUnitriangular {n : ℕ} {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) : Prop :=
  A.BlockTriangular id ∧ ∀ i, A i i = 1

/-- The diagonal entries of a product of two upper triangular matrices. -/
theorem diag_mul_of_blockTriangular {n : ℕ} {F : Type*} [Field F]
    {A B : Matrix (Fin n) (Fin n) F} (hA : A.BlockTriangular id) (hB : B.BlockTriangular id)
    (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hA h, zero_mul]
    · rw [hB h, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **Definition (Unitriangular matrices).** The unitriangular group `U_n(F)` is the set of the
upper unitriangular `n × n` matrices over a field `F`, with the matrix product. It is a subgroup
of `GL_n(F)`. -/
@[book "def:syl-unitriangular"]
def unitriangular (n : ℕ) (F : Type*) [Field F] : Subgroup (GL (Fin n) F) where
  carrier := {A | IsUnitriangular (A : Matrix (Fin n) (Fin n) F)}
  mul_mem' {A B} hA hB := by
    refine ⟨hA.1.mul hB.1, fun i => ?_⟩
    rw [Units.val_mul, diag_mul_of_blockTriangular hA.1 hB.1, hA.2, hB.2, one_mul]
  one_mem' := ⟨Matrix.blockTriangular_one, fun i => Matrix.one_apply_eq i⟩
  inv_mem' {A} hA := by
    have hT : ((A⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).BlockTriangular id := by
      rw [Matrix.coe_units_inv]
      exact Matrix.blockTriangular_inv_of_blockTriangular hA.1
    refine ⟨hT, fun i => ?_⟩
    have h := diag_mul_of_blockTriangular hT hA.1 i
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_eq, hA.2, mul_one] at h
    exact h.symm

/-- **Proposition (The Frattini argument).** Let `G` be a finite group, `H` a normal subgroup of
`G` and `P` a Sylow `p`-subgroup of `H`. Then `G = H N_G(P)`. In Mathlib this is
`Sylow.normalizer_sup_eq_top`, with `P` seen as a subgroup of `G`. -/
@[book "prop:syl-frattini"]
theorem frattini [Finite G] {p : ℕ} [Fact p.Prime] (H : Subgroup G) [H.Normal] (P : Sylow p H) :
    (H : Set G) * (Subgroup.normalizer ((P : Subgroup H).map H.subtype : Set G) : Set G) =
      Set.univ := by
  rw [← Subgroup.normal_mul, sup_comm, Sylow.normalizer_sup_eq_top P, Subgroup.coe_top]

/-- **Proposition (The normalizer of a normalizer).** Let `P` be a Sylow `p`-subgroup of a finite
group `G`, and let `N = N_G(P)`. Then `N_G(N) = N`. -/
@[book "prop:syl-normalizer-self"]
theorem normalizer_normalizer_sylow [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    Subgroup.normalizer (Subgroup.normalizer (P : Set G) : Set G) =
      Subgroup.normalizer (P : Set G) :=
  P.normalizer_normalizer

end Math3.A3
