/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A3.Ch07Products

/-!
# A3 Groups, Chapter 7: solutions

The solutions of the Lean exercises of Chapter 7 of A3 Groups, stated in
`Math3.Exercises.A3.Ch07Products`. Each proof here is complete.
-/

namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

/-- Solution of the exercise `exr:sdp-orders`. By the theorem on products of cyclic groups,
`Z/m × Z/n` is cyclic exactly when `gcd(m, n) = 1`, and `gcd(2, 4) = 2`, `gcd(4, 9) = 1`. -/
@[book "exr:sdp-orders"]
theorem sdpOrders : SdpOrders :=
  ⟨fun h => absurd ((zmod_prod_isAddCyclic_iff 2 4).1.mp h) (by decide),
    (zmod_prod_isAddCyclic_iff 4 9).1.mpr (by decide)⟩

/-- Solution of the exercise `exr:sdp-normal-sylow`. Put `|P| = p^a`, so `|G| = p^a q^b` and a
Sylow `q`-subgroup `Q` has `q^b` elements. Then `|P| |Q| = |G|`, and `P ∩ Q = {e}` because the
orders of the elements of `P ∩ Q` are powers of both `p` and `q`. -/
@[book "exr:sdp-normal-sylow"]
theorem sdpNormalSylow : SdpNormalSylow := by
  intro G _ _ p q hp hq hpq P _ b hb Q
  have hG : Nat.card G = q ^ b * Nat.card P := by
    rw [← hb, mul_comm]
    exact (Subgroup.card_mul_index (P : Subgroup G)).symm
  have hqP : ¬q ∣ Nat.card P := by
    rw [Sylow.card_eq_multiplicity]
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp
      (hq.out.dvd_of_dvd_pow h)).symm
  have hQ : Nat.card Q = q ^ b := by
    rw [Sylow.card_eq_multiplicity, factorization_eq_of_eq_pow_mul hq.out hG hqP]
  refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ ?_
  · rw [hQ, hG, mul_comm]
  · exact IsPGroup.disjoint_of_ne p q hpq _ _ P.isPGroup' Q.isPGroup'

/-- Solution of the exercise `exr:sdp-coprime-split`. Write `1 = um + vn`. Then
`g = (g^m)^u (g^n)^v`, which is `e` when `g^m = g^n = e`. In general `g = g^{vn} g^{um}`, and
`(g^{vn})^m = (g^{mn})^v = e` and `(g^{um})^n = (g^{mn})^u = e`. -/
@[book "exr:sdp-coprime-split"]
theorem sdpCoprimeSplit : SdpCoprimeSplit := by
  intro G _ _ m n hmn hcard
  have hb := Nat.gcd_eq_gcd_ab m n
  rw [Nat.Coprime.gcd_eq_one hmn, Nat.cast_one] at hb
  have hsplit : ∀ g : G, g = g ^ ((m : ℤ) * m.gcdA n) * g ^ ((n : ℤ) * m.gcdB n) := by
    intro g
    rw [← zpow_add, ← hb, zpow_one]
  have hmn1 : ∀ g : G, g ^ (m * n) = 1 := fun g => hcard ▸ pow_card_eq_one'
  refine ⟨fun g h1 h2 => ?_, fun g => ⟨g ^ ((n : ℤ) * m.gcdB n), g ^ ((m : ℤ) * m.gcdA n),
    ?_, ?_, ?_⟩⟩
  · rw [hsplit g, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, h1, h2, one_zpow, one_zpow,
      mul_one]
  · rw [← zpow_natCast, ← zpow_mul, mul_comm, ← mul_assoc, mul_comm (m : ℤ), ← Nat.cast_mul,
      mul_comm n, zpow_mul, zpow_natCast, hmn1, one_zpow]
  · rw [← zpow_natCast, ← zpow_mul, mul_comm, ← mul_assoc, ← Nat.cast_mul, mul_comm n,
      zpow_mul, zpow_natCast, hmn1, one_zpow]
  · rw [mul_comm]
    exact hsplit g

end Math3.Solutions.A3
