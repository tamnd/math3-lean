/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A3.Ch08AbelianGroups

/-!
# A3 Groups, Chapter 8: exercises

The Lean form of some exercises of Chapter 8 of A3 Groups. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.A3.Ch08AbelianGroups`.
-/

namespace Math3.Exercises.A3

open Math3.A3

/-- **Exercise (units modulo a power of 2).** Prove that `5^{2^j} ≡ 1 + 2^{j+2} (mod 2^{j+3})` for
every `j ≥ 0`, and deduce that `5` has order `2^n` modulo `2^{n+2}`.

Partial: These are tasks 1 and 2. Task 3, the three elements of order 2, is not proved in Lean. -/
@[book "exr:fab-units-two"]
def FabUnitsTwo : Prop :=
  (∀ j : ℕ, (5 : ℤ) ^ (2 ^ j) ≡ 1 + 2 ^ (j + 2) [ZMOD 2 ^ (j + 3)]) ∧
    ∀ n : ℕ, orderOf (5 : ZMod (2 ^ (n + 2))) = 2 ^ n

/-- Replace `sorry` by your proof. -/
theorem fabUnitsTwo : FabUnitsTwo := by
  sorry

/-- **Exercise (subgroups of all orders).** Let `G` be a finite abelian group, and let `m` divide
`|G|`. Show that `G` has a subgroup of order `m`.

Partial: This is the first task. The example of a group that is not abelian is not proved in
Lean. -/
@[book "exr:fab-subgroups-all-orders"]
def FabSubgroupsAllOrders : Prop :=
  ∀ (G : Type) [CommGroup G] [Finite G] (m : ℕ), m ∣ Nat.card G →
    ∃ H : Subgroup G, Nat.card H = m

/-- Replace `sorry` by your proof. -/
theorem fabSubgroupsAllOrders : FabSubgroupsAllOrders := by
  sorry

/-- **Exercise (an element of maximal order).** Let `g` and `h` in an abelian group have orders `m`
and `n` with `gcd(m, n) = 1`. Show that `gh` has order `mn`.

Partial: This is task 1. Tasks 2 and 3, which lead to an element whose order is the exponent, are
not proved in Lean. -/
@[book "exr:fab-exponent-element"]
def FabExponentElement : Prop :=
  ∀ (G : Type) [CommGroup G] (g h : G), (orderOf g).Coprime (orderOf h) →
    orderOf (g * h) = orderOf g * orderOf h

/-- Replace `sorry` by your proof. -/
theorem fabExponentElement : FabExponentElement := by
  sorry

end Math3.Exercises.A3
