/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A3.Ch12SmallGroups

/-!
# A3 Groups, Chapter 12: solutions

The solutions of the Lean exercises of Chapter 12 of A3 Groups, stated in
`Math3.Exercises.A3.Ch12SmallGroups`. Each proof here is complete.
-/

namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

/-- Solution of the exercise `exr:cls-order-nine`. A group of order `3^2` is abelian. -/
@[book "exr:cls-order-nine"]
theorem clsOrderNine : ClsOrderNine := by
  intro G _ hG _
  have h : Nat.card G = 3 ^ 2 := hG.trans (by norm_num)
  exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq h).is_comm.comm

/-- Solution of the exercise `exr:cls-order-21`. We have `2^3 = 8 = 1` in `ℤ/7` and `2 ≠ 1`, and
3 is a prime. -/
@[book "exr:cls-order-21"]
theorem clsOrder21 : ClsOrder21 := by
  intro u hu
  apply orderOf_eq_prime
  · ext
    rw [Units.val_pow_eq_pow_val, hu, Units.val_one]
    decide
  · intro h
    rw [h, Units.val_one] at hu
    exact absurd hu (by decide)

/-- Solution of the exercise `exr:cls-two-p`. A conjugate of the element `x` of order 2 has order
2, so it is `x`, and `x` is central. By Cauchy's theorem there is `y` of order `p`. Then `y` and
`x` commute and have coprime orders, so `y x` has order `2p = |G|`. -/
@[book "exr:cls-two-p"]
theorem clsTwoP : ClsTwoP := by
  intro p hp G _ hp2 hG ⟨x, hx, hu⟩
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hG]; exact Nat.mul_ne_zero two_ne_zero hp.out.ne_zero)
  have hc : ∀ g : G, g * x = x * g := by
    intro g
    have h1 : orderOf (g * x * g⁻¹) = 2 := by
      rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, hx]
    exact mul_inv_eq_iff_eq_mul.mp (hu _ h1)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) p (by rw [hG]; exact dvd_mul_left p 2)
  have hco : (orderOf y).Coprime (orderOf x) := by
    rw [hy, hx]
    exact (Nat.coprime_primes hp.out Nat.prime_two).mpr hp2
  have hord : orderOf (y * x) = p * 2 := by
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (hc y) hco, hy, hx]
  exact isCyclic_of_orderOf_eq_card (y * x) (by rw [hord, hG, mul_comm])

end Math3.Solutions.A3
