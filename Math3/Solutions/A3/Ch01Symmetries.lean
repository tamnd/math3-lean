/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Ring
import Math3.Exercises.A3.Ch01Symmetries

/-!
# A3 Groups, Chapter 1: solutions

The solutions of the Lean exercises of Chapter 1 of A3 Groups, stated in
`Math3.Exercises.A3.Ch01Symmetries`. Each proof here is complete.
-/

namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

/-- Solution of the exercise `exr:grp-order-of-power`. The order of `g^k` is
`18 / gcd(18, k)`, so the orders are 9, 3, 2 and 9. Inversion and conjugation by `h` are
isomorphisms, and an isomorphism keeps the order. -/
@[book "exr:grp-order-of-power"]
theorem grpOrderOfPower : GrpOrderOfPower := by
  intro G _
  refine ⟨fun g hg => ?_, orderOf_inv, fun g h => MulEquiv.orderOf_eq (MulAut.conj h) g⟩
  have hfin : IsOfFinOrder g := orderOf_pos_iff.1 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [(order_of_power hfin _).1, hg] <;> decide

/-- Solution of the exercise `exr:grp-exponent-two`. Each element is its own inverse, so
`ab = (ab)⁻¹ = b⁻¹a⁻¹ = ba`. -/
@[book "exr:grp-exponent-two"]
theorem grpExponentTwo : GrpExponentTwo := by
  have := isKleinFour_kleinFour
  refine ⟨fun G _ h a b => ?_, IsKleinFour.card_four, fun g => ?_⟩
  · have hinv : ∀ x : G, x⁻¹ = x := fun x =>
      inv_eq_of_mul_eq_one_right (by rw [← sq]; exact h x)
    calc a * b = (a * b)⁻¹ := (hinv _).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hinv, hinv]
  · rw [sq]
    calc g * g = g * g⁻¹ := by rw [IsKleinFour.inv_eq_self]
      _ = 1 := mul_inv_cancel g

/-- Solution of the exercise `exr:grp-square-of-product`. The equation `abab = aabb` holds
exactly when `ba = ab`, by cancellation of `a` on the left and of `b` on the right. -/
@[book "exr:grp-square-of-product"]
theorem grpSquareOfProduct : GrpSquareOfProduct := by
  intro G _
  constructor
  · intro h a b
    rw [sq, sq, sq]
    calc a * b * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
      _ = a * (a * b) * b := by rw [h b a]
      _ = a * a * (b * b) := by simp only [mul_assoc]
  · intro h a b
    have h1 := h a b
    rw [sq, sq, sq] at h1
    have h2 : a * (b * a * b) = a * (a * b * b) := by simpa only [mul_assoc] using h1
    exact (mul_right_cancel (mul_left_cancel h2)).symm

/-- Solution of the exercise `exr:grp-dihedral-reflections`. In Mathlib `r i * sr j = sr (j - i)`
and `sr i * sr j = r (j - i)`, so `r^k s` is the reflection `sr (-k)`, of order 2. -/
@[book "exr:grp-dihedral-reflections"]
theorem grpDihedralReflections : GrpDihedralReflections := by
  intro n _
  refine ⟨fun k => ?_, fun a b => ?_⟩
  · rw [DihedralGroup.r_mul_sr]
    exact DihedralGroup.orderOf_sr _
  · rw [DihedralGroup.r_mul_sr, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_sr]
    congr 1
    ring

end Math3.Solutions.A3
