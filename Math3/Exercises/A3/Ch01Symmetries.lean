/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A3.Ch01Symmetries

/-!
# A3 Groups, Chapter 1: exercises

The Lean form of some exercises of Chapter 1 of A3 Groups. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.A3.Ch01Symmetries`.
-/

namespace Math3.Exercises.A3

open Math3.A3

/-- **Exercise (orders of powers).** Let `g` have order 18. Find the orders of `g⁴`, `g⁶`, `g⁹`
and `g¹⁰`. Show that `g` and `g⁻¹` have the same order, and that `g` and `hgh⁻¹` have the same
order, for all elements `g` and `h` of a group.

In Lean: the statement holds the four orders and the two facts. -/
@[book "exr:grp-order-of-power"]
def GrpOrderOfPower : Prop :=
  ∀ (G : Type) [Group G], (∀ g : G, orderOf g = 18 →
      orderOf (g ^ 4) = 9 ∧ orderOf (g ^ 6) = 3 ∧ orderOf (g ^ 9) = 2 ∧ orderOf (g ^ 10) = 9) ∧
    (∀ g : G, orderOf g⁻¹ = orderOf g) ∧ ∀ g h : G, orderOf (h * g * h⁻¹) = orderOf g

/-- Replace `sorry` by your proof. -/
theorem grpOrderOfPower : GrpOrderOfPower := by
  sorry

/-- **Exercise (exponent two).** Let `G` be a group in which `g² = e` for every `g`. Show that
`G` is abelian. Give an example of such a group with four elements.

In Lean: the example is the Klein four-group. -/
@[book "exr:grp-exponent-two"]
def GrpExponentTwo : Prop :=
  (∀ (G : Type) [Group G], (∀ g : G, g ^ 2 = 1) → IsAbelian G) ∧
    Nat.card KleinFour = 4 ∧ ∀ g : KleinFour, g ^ 2 = 1

/-- Replace `sorry` by your proof. -/
theorem grpExponentTwo : GrpExponentTwo := by
  sorry

/-- **Exercise (square of a product).** Show that a group `G` is abelian exactly when
`(ab)² = a²b²` for all `a` and `b` in `G`. -/
@[book "exr:grp-square-of-product"]
def GrpSquareOfProduct : Prop :=
  ∀ (G : Type) [Group G], IsAbelian G ↔ ∀ a b : G, (a * b) ^ 2 = a ^ 2 * b ^ 2

/-- Replace `sorry` by your proof. -/
theorem grpSquareOfProduct : GrpSquareOfProduct := by
  sorry

/-- **Exercise (reflections of a polygon).** Let `n ≥ 3`. Show that every element `r^k s` of
`Dₙ` has order 2, and that the product of two reflections is a turn:
`(r^a s)(r^b s) = r^(a-b)`.

In Lean: the turn `r^k` is `DihedralGroup.r k` and the reflection `s` is `DihedralGroup.sr 0`.

Partial: Tasks 1 and 2 are stated and proved. Task 3, on the products of `s` and `rs`, is not proved
in Lean. -/
@[book "exr:grp-dihedral-reflections"]
def GrpDihedralReflections : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∀ k : ZMod n, orderOf (DihedralGroup.r k * DihedralGroup.sr 0 : Dihedral n) = 2) ∧
      ∀ a b : ZMod n, (DihedralGroup.r a * DihedralGroup.sr 0) *
        (DihedralGroup.r b * DihedralGroup.sr 0) = (DihedralGroup.r (a - b) : Dihedral n)

/-- Replace `sorry` by your proof. -/
theorem grpDihedralReflections : GrpDihedralReflections := by
  sorry

end Math3.Exercises.A3
