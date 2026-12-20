/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Math3.Exercises.A3.Ch04GroupActions

/-!
# A3 Groups, Chapter 4: solutions

The solutions of the Lean exercises of Chapter 4 of A3 Groups, stated in
`Math3.Exercises.A3.Ch04GroupActions`. Each proof here is complete.
-/

namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

/-- Solution of the exercise `exr:act-order-p-cubed`. The order of `Z(G)` divides `p³`, so it
is `p^k` with `k ≤ 3`. The center of a `p`-group is not trivial, so `k ≠ 0`. If `k = 2`, then
`G/Z(G)` has order `p` and is cyclic, so `G` is abelian. If `k = 3`, then `Z(G) = G`. -/
@[book "exr:act-order-p-cubed"]
theorem actOrderPCubed : ActOrderPCubed := by
  intro p G _ hp hG hna
  have : Fact p.Prime := ⟨hp⟩
  have hfin : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero 3 hp.ne_zero)
  have hab_of_top : Subgroup.center G = ⊤ → IsAbelian G := fun h a b => by
    have ha : a ∈ Subgroup.center G := h ▸ Subgroup.mem_top a
    exact (Subgroup.mem_center_iff.1 ha b).symm
  obtain ⟨k, hk3, hk⟩ :=
    (Nat.dvd_prime_pow hp).1 (hG ▸ (Subgroup.center G).card_subgroup_dvd_card)
  interval_cases k
  · have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1
      (by rw [hG]; exact Nat.one_lt_pow (by norm_num) hp.one_lt)
    have h1 := Finite.one_lt_card_iff_nontrivial.2 (IsPGroup.of_card hG).center_nontrivial
    rw [hk] at h1
    simp at h1
  · exact hk.trans (pow_one p)
  · have hq := (Subgroup.center G).card_eq_card_quotient_mul_card_subgroup
    rw [hG, hk] at hq
    have hq' : Nat.card (G ⧸ Subgroup.center G) = p := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2)
      rw [← hq]
      ring
    have := isCyclic_of_prime_card hq'
    have hc := isMulCommutative_of_isCyclic_quotient_center_self G
    exact (hna fun a b => hc.is_comm.comm a b).elim
  · exact absurd (hab_of_top (Subgroup.eq_top_of_card_eq _ (hk.trans hG.symm))) hna

/-- Solution of the exercise `exr:act-smallest-prime-proof`, by the theorem
`Math3.A3.smallest_prime_index_normal`. -/
@[book "exr:act-smallest-prime-proof"]
theorem actSmallestPrimeProof : ActSmallestPrimeProof :=
  fun _ _ H _ hp hdvd hmin hH => smallest_prime_index_normal H hp hdvd hmin hH

/-- Solution of the exercise `exr:act-stabilizer-conjugate`. Both parts are in Mathlib:
`stabilizer_smul_eq_stabilizer_map_conj` and `MulAction.smul_fixedBy`. -/
@[book "exr:act-stabilizer-conjugate"]
theorem actStabilizerConjugate : ActStabilizerConjugate := fun _ X _ _ x g h =>
  ⟨MulAction.stabilizer_smul_eq_stabilizer_map_conj g x, (MulAction.smul_fixedBy X g h).symm⟩

/-- Solution of the exercise `exr:act-commuting-probability`. The pairs that commute are the
pairs `(x, y)` with `y ∈ C_G(x)`, and Burnside's lemma for the action by conjugation counts them.
This is `card_comm_eq_card_conjClasses_mul_card` in Mathlib. -/
@[book "exr:act-commuting-probability"]
theorem actCommutingProbability : ActCommutingProbability := fun G _ =>
  card_comm_eq_card_conjClasses_mul_card G

end Math3.Solutions.A3
