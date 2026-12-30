/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Math3.F8.Ch04OrderedGroups

/-!
# F8 Chapter 4: ordered groups with division with remainder

This module has the algebra for the elimination of quantifiers in the theory of the integers with
addition, in Chapter 4 of the volume F8.

* `QelmIsZGroup G`: an ordered abelian group with a least positive element `1` and with division
  with remainder by each integer `n ≥ 2`.
* `QelmLinked H`: pairs of elements of two groups that have the same signs and the same divisors.
* `qelm_int_same`: the main step of the elimination. A solution of finitely many conditions
  `m x + c > 0`, `m x + c < 0` and `n ∣ m x + c` in one group has a partner in the other group.
-/

namespace Math3.F8

universe w w'

/-- An ordered abelian group with an element `1` such that `0 < 1`, there is no `x` with
`0 < x < 1`, and division by each `n ≥ 2` leaves one of the remainders `0, 1, ..., n - 1`. -/
structure QelmIsZGroup (G : Type w) [AddCommGroup G] [LinearOrder G] [One G] : Prop
    extends IsOrderedAddMonoid G where
  one_pos : (0 : G) < 1
  one_least : ∀ x : G, ¬ (0 < x ∧ x < 1)
  div : ∀ n : ℕ, 2 ≤ n → ∀ x : G, ∃ (y : G) (r : ℕ), r < n ∧ x = n • y + r • (1 : G)

section Group

variable {G : Type w} [AddCommGroup G] [LinearOrder G] [One G] (hG : QelmIsZGroup G)

include hG

theorem QelmIsZGroup.one_le {x : G} (hx : 0 < x) : 1 ≤ x :=
  not_lt.1 fun h => hG.one_least x ⟨hx, h⟩

theorem QelmIsZGroup.zdiv {n : ℤ} (hn : 0 < n) (x : G) :
    ∃ (y : G) (r : ℤ), 0 ≤ r ∧ r < n ∧ x = n • y + r • (1 : G) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
  obtain h | h := lt_or_ge k 2
  · have h1 : k = 1 := by omega
    subst h1
    exact ⟨x, 0, le_rfl, hn, by rw [Nat.cast_one, one_smul, zero_smul, add_zero]⟩
  · obtain ⟨y, r, hr, hx⟩ := hG.div k h x
    exact ⟨y, r, Int.natCast_nonneg r, by exact_mod_cast hr,
      by rw [natCast_zsmul, natCast_zsmul]; exact hx⟩

theorem QelmIsZGroup.zsmul_one_pos {r : ℤ} (hr : 0 < r) : 0 < r • (1 : G) := by
  have := hG.toIsOrderedAddMonoid
  exact (qelm_zsmul_pos_iff hr _).2 hG.one_pos

/-- If `0 ≤ n y + r` with `r < n`, then `0 ≤ y`. -/
theorem QelmIsZGroup.quotient_nonneg {n r : ℤ} (hn : 0 < n) (hr : r < n) {y : G}
    (h : 0 ≤ n • y + r • (1 : G)) : 0 ≤ y := by
  have := hG.toIsOrderedAddMonoid
  refine not_lt.1 fun hy => h.not_gt ?_
  have h1 : 0 ≤ -y - 1 := sub_nonneg.2 (hG.one_le (neg_pos.2 hy))
  have h2 : 0 ≤ n • (-y - 1) := zsmul_nonneg h1 hn.le
  have h3 : 0 < (n - r) • (1 : G) := hG.zsmul_one_pos (sub_pos.2 hr)
  have h4 : -(n • y + r • (1 : G)) = n • (-y - 1) + (n - r) • (1 : G) := by module
  rw [← neg_pos, h4]
  exact add_pos_of_nonneg_of_pos h2 h3

/-- The remainder `r` with `0 ≤ r < n` is a multiple of `n` only for `r = 0`. -/
theorem QelmIsZGroup.remainder {n r : ℤ} (hr0 : 0 ≤ r) (hr : r < n) {y : G}
    (h : r • (1 : G) = n • y) : r = 0 := by
  have := hG.toIsOrderedAddMonoid
  have hn : 0 < n := hr0.trans_lt hr
  refine hr0.eq_or_lt.elim Eq.symm fun h0 => ?_
  have h1 : 0 < y := (qelm_zsmul_pos_iff hn _).1 (h ▸ hG.zsmul_one_pos h0)
  have h2 : 0 ≤ n • (y - 1) := zsmul_nonneg (sub_nonneg.2 (hG.one_le h1)) hn.le
  have h3 : 0 < (n - r) • (1 : G) := hG.zsmul_one_pos (sub_pos.2 hr)
  have h4 : n • (y - 1) + (n - r) • (1 : G) = 0 := by
    have h5 : n • (y - 1) + (n - r) • (1 : G) = n • y - r • (1 : G) := by module
    rw [h5, h, sub_self]
  exact absurd h4 (add_pos_of_nonneg_of_pos h2 h3).ne'

/-- The integer `n` divides `k` if and only if it divides `k · 1` in the group. -/
theorem QelmIsZGroup.dvd_iff {n : ℤ} (hn : 0 < n) (k : ℤ) :
    (∃ y : G, k • (1 : G) = n • y) ↔ n ∣ k := by
  constructor
  · rintro ⟨y, hy⟩
    refine Int.dvd_of_emod_eq_zero (hG.remainder (Int.emod_nonneg k hn.ne')
      (Int.emod_lt_of_pos k hn) (y := y - (k / n) • (1 : G)) ?_)
    have h1 : k % n = k - n * (k / n) := by
      have := Int.mul_ediv_add_emod k n
      omega
    rw [h1, sub_smul, hy]
    module
  · rintro ⟨j, rfl⟩
    exact ⟨j • (1 : G), mul_smul _ _ _⟩

end Group

/-- The integers are such a group. -/
theorem qelm_int_group : QelmIsZGroup ℤ :=
  { toIsOrderedAddMonoid := inferInstance
    one_pos := one_pos
    one_least := fun x h => by omega
    div := fun n hn x => by
      have hn0 : (0 : ℤ) < n := by omega
      refine ⟨x / n, (x % n).toNat, ?_, ?_⟩
      · have := Int.emod_lt_of_pos x hn0
        have := Int.emod_nonneg x hn0.ne'
        omega
      · have h1 : (((x % n).toNat : ℕ) : ℤ) = x % n := Int.toNat_of_nonneg
          (Int.emod_nonneg x hn0.ne')
        rw [nsmul_eq_mul, nsmul_eq_mul, mul_one, h1]
        exact (Int.mul_ediv_add_emod x n).symm }

/-- Two integers with a nonzero factor have the same sign. -/
theorem qelm_sameSign_zsmul_ne {M : Type w} [AddCommGroup M] [LinearOrder M] {N : Type w'}
    [AddCommGroup N] [LinearOrder N] [IsOrderedAddMonoid M] [IsOrderedAddMonoid N] {n : ℤ}
    (hn : n ≠ 0) {x : M} {y : N} : QelmSameSign (n • x) (n • y) ↔ QelmSameSign x y := by
  obtain h | h := lt_or_gt_of_ne hn
  · rw [← qelm_sameSign_neg_iff, ← neg_smul, ← neg_smul]
    exact qelm_sameSign_zsmul (neg_pos.2 h)
  · exact qelm_sameSign_zsmul h

theorem qelm_dvd_add {G : Type w} [AddCommGroup G] (n : ℤ) (a b : G) :
    (∃ y, n • a + b = n • y) ↔ ∃ y, b = n • y := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y - a, ?_⟩
    rw [smul_sub, ← hy, add_sub_cancel_left]
  · rintro ⟨y, hy⟩
    exact ⟨a + y, by rw [hy, smul_add]⟩

section Linked

variable {M : Type w} [AddCommGroup M] [LinearOrder M] [One M] {N : Type w'} [AddCommGroup N]
  [LinearOrder N] [One N]

/-- A group `H` of pairs `(x, y)` such that `x` and `y` always have the same sign and are divisible
by the same integers. The pair `(1, 1)` is in `H`. -/
structure QelmLinked (H : AddSubgroup (M × N)) : Prop where
  one : ((1, 1) : M × N) ∈ H
  pos : ∀ z ∈ H, 0 < z.1 ↔ 0 < z.2
  dvd : ∀ z ∈ H, ∀ n : ℤ, 0 < n → ((∃ y, z.1 = n • y) ↔ ∃ y, z.2 = n • y)

variable {H : AddSubgroup (M × N)}

theorem QelmLinked.sign (hH : QelmLinked H) (hM : QelmIsZGroup M) (hN : QelmIsZGroup N)
    {z : M × N} (hz : z ∈ H) : QelmSameSign z.1 z.2 := by
  have := hM.toIsOrderedAddMonoid
  have := hN.toIsOrderedAddMonoid
  refine ⟨hH.pos z hz, ?_⟩
  have h := hH.pos (-z) (H.neg_mem hz)
  rwa [Prod.fst_neg, Prod.snd_neg, neg_pos, neg_pos] at h

theorem QelmLinked.smul_one (hH : QelmLinked H) (k : ℤ) :
    ((k • (1 : M), k • (1 : N)) : M × N) ∈ H :=
  H.zsmul_mem hH.one k

/-- The step for the order: `K u` and `K u'` have the same place with respect to finitely many
linked elements. -/
theorem qelm_int_cut (hH : QelmLinked H) (hM : QelmIsZGroup M) (hN : QelmIsZGroup N) {K : ℤ}
    (hK : 0 < K) {ι : Type*} [Finite ι] (p : ι → M × N) (hp : ∀ i, p i ∈ H) (u : M) :
    ∃ u' : N, ∀ i, QelmSameSign (K • u - (p i).1) (K • u' - (p i).2) := by
  classical
  have := hM.toIsOrderedAddMonoid
  have := hN.toIsOrderedAddMonoid
  have := Fintype.ofFinite ι
  have hdiv : ∀ i, ∃ (w : M) (w' : N) (s : ℤ), 0 ≤ s ∧ s < K ∧
      (p i).1 = K • w + s • (1 : M) ∧ (p i).2 = K • w' + s • (1 : N) := fun i => by
    obtain ⟨w, s, hs0, hs, hw⟩ := hM.zdiv hK (p i).1
    have hz : p i - (s • (1 : M), s • (1 : N)) ∈ H := H.sub_mem (hp i) (hH.smul_one s)
    obtain ⟨w', hw'⟩ := (hH.dvd _ hz K hK).1 ⟨w, sub_eq_of_eq_add hw⟩
    exact ⟨w, w', s, hs0, hs, hw, eq_add_of_sub_eq hw'⟩
  by_cases h : ∃ i, (p i).1 ≤ K • u
  · obtain ⟨i₀, hi₀⟩ := h
    obtain ⟨i, hi, hmax⟩ := (Finset.univ.filter fun i => (p i).1 ≤ K • u).exists_max_image
      (fun i => (p i).1) ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
    have hiu : (p i).1 ≤ K • u := (Finset.mem_filter.1 hi).2
    obtain he | hlt := hiu.eq_or_lt
    · obtain ⟨u', hu'⟩ := (hH.dvd _ (hp i) K hK).1 ⟨u, he⟩
      refine ⟨u', fun j => ?_⟩
      rw [← he, ← hu']
      exact hH.sign hM hN (H.sub_mem (hp i) (hp j))
    · obtain ⟨w, w', s, hs0, hs, hw, hw'⟩ := hdiv i
      refine ⟨w' + 1, fun j => ?_⟩
      obtain hj | hj := le_or_gt (p j).1 (K • u)
      · have h1 : (p j).1 ≤ (p i).1 := hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
        refine qelm_sameSign_pos (sub_pos.2 (h1.trans_lt hlt)) ?_
        have h2 := hH.sign hM hN (H.sub_mem (hp i) (hp j))
        have h3 : 0 ≤ (p i).2 - (p j).2 := not_lt.1 fun h4 =>
          (sub_nonneg.2 h1).not_gt (h2.2.2 h4)
        have h4 : K • (w' + 1) - (p j).2 = (p i).2 - (p j).2 + (K - s) • (1 : N) := by
          rw [hw']
          module
        rw [h4]
        exact add_pos_of_nonneg_of_pos h3 (hN.zsmul_one_pos (sub_pos.2 hs))
      · refine qelm_sameSign_neg (sub_neg.2 hj) ?_
        have hwu : w < u := by
          refine (zsmul_lt_zsmul_iff_right hK).1 (lt_of_le_of_lt ?_ hlt)
          rw [hw]
          refine le_add_of_nonneg_right (zsmul_nonneg hM.one_pos.le hs0)
        have h1 : 0 ≤ K • (u - w - 1) :=
          zsmul_nonneg (sub_nonneg.2 (hM.one_le (sub_pos.2 hwu))) hK.le
        have hz := H.sub_mem (H.add_mem (hp i) (hH.smul_one (K - s))) (hp j)
        have h2 : (p i).1 + (K - s) • (1 : M) - (p j).1 < 0 := by
          have h3 : (p i).1 + (K - s) • (1 : M) - (p j).1 =
              (K • u - (p j).1) - K • (u - w - 1) := by
            rw [hw]
            module
          rw [h3]
          exact sub_neg.2 ((sub_neg.2 hj).trans_le h1)
        have h4 : K • (w' + 1) - (p j).2 = (p i).2 + (K - s) • (1 : N) - (p j).2 := by
          rw [hw']
          module
        rw [h4]
        exact (hH.sign hM hN hz).2.1 h2
  · obtain hι | hι := isEmpty_or_nonempty ι
    · exact ⟨0, fun i => isEmptyElim i⟩
    · obtain ⟨i, _, hmin⟩ := Finset.univ.exists_min_image (fun i => (p i).1)
        (Finset.univ_nonempty (α := ι))
      obtain ⟨w, w', s, hs0, hs, hw, hw'⟩ := hdiv i
      refine ⟨w' - 1, fun j => ?_⟩
      refine qelm_sameSign_neg (sub_neg.2 (not_le.1 fun h1 => h ⟨j, h1⟩)) ?_
      have h2 := hH.sign hM hN (H.sub_mem (hp j) (hp i))
      have h3 : 0 ≤ (p j).2 - (p i).2 := not_lt.1 fun h4 =>
        (sub_nonneg.2 (hmin j (Finset.mem_univ j))).not_gt (h2.2.2 h4)
      have h4 : K • (w' - 1) - (p j).2 = -((p j).2 - (p i).2 + (s + K) • (1 : N)) := by
        rw [hw']
        module
      rw [h4, neg_lt_zero]
      exact add_pos_of_nonneg_of_pos h3 (hN.zsmul_one_pos (by omega))

/-- The main step of the elimination. For finitely many expressions `m x + c` with linked constants
and finitely many divisors `n`, each `d` in `M` has a partner `e` in `N`: the values of `m x + c` at
`d` and `e` have the same signs and are both divisible by `n` or both not. -/
theorem qelm_int_same (hH : QelmLinked H) (hM : QelmIsZGroup M) (hN : QelmIsZGroup N)
    {ι : Type*} [Finite ι] (m n : ι → ℤ) (hn : ∀ i, 0 < n i) (c : ι → M × N)
    (hc : ∀ i, c i ∈ H) (d : M) :
    ∃ e : N, ∀ i, QelmSameSign (m i • d + (c i).1) (m i • e + (c i).2) ∧
      ((∃ y, m i • d + (c i).1 = n i • y) ↔ ∃ y, m i • e + (c i).2 = n i • y) := by
  classical
  have := hM.toIsOrderedAddMonoid
  have := hN.toIsOrderedAddMonoid
  have := Fintype.ofFinite ι
  let q : ι → ℤ := fun i => if m i = 0 then 1 else |m i|
  have hq : ∀ i, 0 < q i := fun i => by
    by_cases h : m i = 0
    · exact one_pos.trans_eq (ite_eq_left h).symm
    · exact (abs_pos.2 h).trans_eq (ite_eq_right h).symm
  obtain ⟨n₀, hn₀, hdvd⟩ : ∃ n₀ : ℤ, 0 < n₀ ∧ ∀ i, n i ∣ n₀ :=
    ⟨∏ i, n i, Finset.prod_pos fun i _ => hn i,
      fun i => Finset.dvd_prod_of_mem n (Finset.mem_univ i)⟩
  obtain ⟨K, hK, hKq⟩ : ∃ K : ℤ, 0 < K ∧ ∀ i, q i ∣ K :=
    ⟨∏ i, q i, Finset.prod_pos fun i _ => hq i,
      fun i => Finset.dvd_prod_of_mem q (Finset.mem_univ i)⟩
  have h1 : ∀ i, ∃ p ∈ H, ∀ (x : M) (y : N), QelmSameSign (K • x - p.1) (K • y - p.2) →
      QelmSameSign (m i • x + (c i).1) (m i • y + (c i).2) := fun i => by
    by_cases hi : m i = 0
    · refine ⟨0, H.zero_mem, fun x y _ => ?_⟩
      rw [hi, zero_smul, zero_smul, zero_add, zero_add]
      exact hH.sign hM hN (hc i)
    · have h2 : m i ∣ K := by
        have h3 := hKq i
        have h4 : q i = |m i| := ite_eq_right hi
        rw [h4] at h3
        exact (abs_dvd _ _).1 h3
      obtain ⟨t, ht⟩ := h2
      have ht0 : t ≠ 0 := fun h => hK.ne' (by rw [ht, h, mul_zero])
      refine ⟨-(t • c i), H.neg_mem (H.zsmul_mem (hc i) t), fun x y h => ?_⟩
      refine (qelm_sameSign_zsmul_ne ht0).1 ?_
      have h3 : t • (m i • x + (c i).1) = K • x - -(t • (c i).1) := by
        rw [ht]
        module
      have h4 : t • (m i • y + (c i).2) = K • y - -(t • (c i).2) := by
        rw [ht]
        module
      rw [h3, h4]
      exact h
  choose p hpH hp using h1
  obtain ⟨u, r, _, _, hu⟩ := hM.zdiv hn₀ d
  obtain ⟨u', hu'⟩ := qelm_int_cut hH hM hN (mul_pos hK hn₀)
    (fun i => p i - ((K * r) • (1 : M), (K * r) • (1 : N)))
    (fun i => H.sub_mem (hpH i) (hH.smul_one _)) u
  refine ⟨n₀ • u' + r • (1 : N), fun i => ⟨hp i d _ ?_, ?_⟩⟩
  · have h2 : K • d - (p i).1 = (K * n₀) • u - ((p i).1 - (K * r) • (1 : M)) := by
      rw [hu]
      module
    have h3 : K • (n₀ • u' + r • (1 : N)) - (p i).2 =
        (K * n₀) • u' - ((p i).2 - (K * r) • (1 : N)) := by module
    rw [h2, h3]
    exact hu' i
  · obtain ⟨t, ht⟩ := hdvd i
    have h2 : m i • d + (c i).1 =
        n i • ((t * m i) • u) + ((m i * r) • (1 : M) + (c i).1) := by
      rw [hu, ht]
      module
    have h3 : m i • (n₀ • u' + r • (1 : N)) + (c i).2 =
        n i • ((t * m i) • u') + ((m i * r) • (1 : N) + (c i).2) := by
      rw [ht]
      module
    rw [h2, h3, qelm_dvd_add, qelm_dvd_add]
    exact hH.dvd _ (H.add_mem (hH.smul_one (m i * r)) (hc i)) (n i) (hn i)

end Linked

end Math3.F8
