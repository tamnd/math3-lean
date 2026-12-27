/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.SemidirectProduct
import Math3.A3.Ch12SmallGroups

/-!
# A3 Groups, Chapter 12: exercises

The Lean form of some exercises of Chapter 12 of A3 Groups. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.A3.Ch12SmallGroups`.
-/

namespace Math3.Exercises.A3

open Math3.A3

/-- **Exercise (order nine).** Let `G` be a group of order 9 with no element of order 9. Show that
`G` is abelian. -/
@[book "exr:cls-order-nine"]
def ClsOrderNine : Prop :=
  ∀ (G : Type) [Group G], Nat.card G = 9 → (∀ g : G, orderOf g ≠ 9) →
    ∀ a b : G, a * b = b * a

/-- Replace `sorry` by your proof. -/
theorem clsOrderNine : ClsOrderNine := by
  sorry

/-- The automorphism `x ↦ c x` of `ℤ/7`, written multiplicatively, for a unit `c` of `ℤ/7`. -/
def cls21MulAut (c : (ZMod 7)ˣ) : MulAut (Multiplicative (ZMod 7)) where
  toFun x := Multiplicative.ofAdd ((c : ZMod 7) * x.toAdd)
  invFun x := Multiplicative.ofAdd ((↑c⁻¹ : ZMod 7) * x.toAdd)
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_mul' x y := by simp [mul_add, ofAdd_add]

theorem cls21MulAut_apply (c : (ZMod 7)ˣ) (x : Multiplicative (ZMod 7)) :
    cls21MulAut c x = Multiplicative.ofAdd ((c : ZMod 7) * x.toAdd) :=
  rfl

theorem cls21MulAut_mul (c d : (ZMod 7)ˣ) :
    cls21MulAut (c * d) = cls21MulAut c * cls21MulAut d := by
  ext x
  simp [cls21MulAut_apply, mul_assoc]

/-- The map `φ : ℤ/3 → Aut(ℤ/7)` with `φ_j(x) = k^j x`, for a unit `k` of `ℤ/7` with `k^3 = 1`. -/
def cls21Twist (k : (ZMod 7)ˣ) (hk : k ^ 3 = 1) :
    Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7)) where
  toFun j := cls21MulAut (k ^ j.toAdd.val)
  map_one' := by
    ext x
    simp [cls21MulAut_apply]
  map_mul' i j := by
    rw [← cls21MulAut_mul, ← pow_add, toAdd_mul, ZMod.val_add]
    congr 1
    conv_rhs => rw [← Nat.mod_add_div (i.toAdd.val + j.toAdd.val) 3]
    rw [pow_add, pow_mul, hk, one_pow, mul_one]

/-- The unit `2` of `ℤ/7`. -/
def cls21Two : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by norm_num)

/-- The unit `4` of `ℤ/7`. -/
def cls21Four : (ZMod 7)ˣ := ZMod.unitOfCoprime 4 (by norm_num)

theorem cls21Two_pow_three : cls21Two ^ 3 = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, cls21Two, ZMod.coe_unitOfCoprime, Units.val_one]
  decide

theorem cls21Four_pow_three : cls21Four ^ 3 = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, cls21Four, ZMod.coe_unitOfCoprime, Units.val_one]
  decide

/-- The group `G = ℤ/7 ⋊_φ ℤ/3` with `φ_1(x) = 2x`, written multiplicatively. -/
abbrev Cls21Group : Type :=
  Multiplicative (ZMod 7) ⋊[cls21Twist cls21Two cls21Two_pow_three] Multiplicative (ZMod 3)

/-- The group `G'` with `φ_1(x) = 4x` in place of `2x`. -/
abbrev Cls21Group' : Type :=
  Multiplicative (ZMod 7) ⋊[cls21Twist cls21Four cls21Four_pow_three] Multiplicative (ZMod 3)

/-- **Exercise (order 21).** Let `G = ℤ/7 ⋊_φ ℤ/3` with `φ_1(x) = 2x`.

1. Show that `2` has order 3 in `U(7)`, so that `φ` is a homomorphism, and that `G` is not
   abelian.
2. Show that every element `(a, j)` with `j ≠ 0` has order 3, and find the order profile of `G`.
3. Let `G'` be the group with `φ_1(x) = 4x` in place of `2x`. Show that `(a, j) ↦ (a, 2j)` is an
   isomorphism from `G'` to `G`.

In Lean: `G` is `Cls21Group` and `G'` is `Cls21Group'`, with `ℤ/7` and `ℤ/3` written
multiplicatively. The homomorphism `φ` is `cls21Twist`, which needs `2^3 = 1` in `U(7)`. -/
@[book "exr:cls-order-21"]
def ClsOrder21 : Prop :=
  (∀ u : (ZMod 7)ˣ, (u : ZMod 7) = 2 → orderOf u = 3) ∧
    (∀ (j : Multiplicative (ZMod 3)) (x : Multiplicative (ZMod 7)),
      cls21Twist cls21Two cls21Two_pow_three j x =
        Multiplicative.ofAdd (2 ^ j.toAdd.val * x.toAdd)) ∧
    (∃ a b : Cls21Group, a * b ≠ b * a) ∧
    (∀ g : Cls21Group, g.right ≠ 1 → orderOf g = 3) ∧
    orderProfile Cls21Group 1 = 1 ∧ orderProfile Cls21Group 3 = 14 ∧
    orderProfile Cls21Group 7 = 6 ∧
    (∀ d, d ≠ 1 → d ≠ 3 → d ≠ 7 → orderProfile Cls21Group d = 0) ∧
    ∃ e : Cls21Group' ≃* Cls21Group, ∀ g, e g = ⟨g.left, g.right ^ 2⟩

/-- Replace `sorry` by your proof. -/
theorem clsOrder21 : ClsOrder21 := by
  sorry

/-- **Exercise (order 2p).** Let `p` be an odd prime and `G` a group of order `2p` with exactly one
element of order 2. Show that `G` is cyclic.

Partial: This is the last task, that `G` is cyclic. That there are either one or `p` elements of
order 2, and that the element of order 2 is central, are not proved in Lean. -/
@[book "exr:cls-two-p"]
def ClsTwoP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G], p ≠ 2 → Nat.card G = 2 * p →
    (∃! x : G, orderOf x = 2) → IsCyclic G

/-- Replace `sorry` by your proof. -/
theorem clsTwoP : ClsTwoP := by
  sorry

end Math3.Exercises.A3
