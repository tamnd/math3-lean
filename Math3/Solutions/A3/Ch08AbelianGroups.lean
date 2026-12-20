/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.Nilpotent
import Math3.Exercises.A3.Ch08AbelianGroups

/-!
# A3 Groups, Chapter 8: solutions

The solutions of the Lean exercises of Chapter 8 of A3 Groups, stated in
`Math3.Exercises.A3.Ch08AbelianGroups`. Each proof here is complete.
-/

namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

/-- Solution of the exercise `exr:fab-units-two`. Write `5 = 1 + 4`. Squaring `1 + 2^{j+2} x`
gives `1 + 2^{j+3} (x + 2^{j+1} x^2)`, so by induction `5^{2^j} = 1 + 2^{j+2} (1 + 2y)` for an
integer `y`. Part 2 is `ZMod.orderOf_five`. -/
@[book "exr:fab-units-two"]
theorem fabUnitsTwo : FabUnitsTwo := by
  refine ⟨fun j => ?_, ZMod.orderOf_five⟩
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (u := (4 : ℤ)) (v := (2 : ℤ))
    Nat.prime_two (by norm_num) (by norm_num) 1 j
  have h5 : (5 : ℤ) = 1 + 4 * 1 := by norm_num
  rw [h5, hy, Int.modEq_iff_dvd]
  exact ⟨-y, by push_cast; ring⟩

/-- Solution of the exercise `exr:fab-subgroups-all-orders`. An abelian group is nilpotent, and
a finite nilpotent group has a normal subgroup of each order that divides `|G|`. -/
@[book "exr:fab-subgroups-all-orders"]
theorem fabSubgroupsAllOrders : FabSubgroupsAllOrders := by
  intro G _ _ m hm
  obtain ⟨H, hH, -⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card hm
  exact ⟨H, hH⟩

/-- Solution of the exercise `exr:fab-exponent-element`. The elements `g` and `h` commute, so
this is `Commute.orderOf_mul_eq_mul_orderOf_of_coprime`. -/
@[book "exr:fab-exponent-element"]
theorem fabExponentElement : FabExponentElement :=
  fun _ _ g h hc => (Commute.all g h).orderOf_mul_eq_mul_orderOf_of_coprime hc

end Math3.Solutions.A3
