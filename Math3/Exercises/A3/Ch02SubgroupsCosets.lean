/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A3.Ch02SubgroupsCosets

/-!
# A3 Groups, Chapter 2: exercises

The Lean form of some exercises of Chapter 2 of A3 Groups. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.A3.Ch02SubgroupsCosets`.
-/

namespace Math3.Exercises.A3

open Math3.A3

/-- **Exercise (union of two subgroups).** Let `H` and `K` be subgroups of a group `G`. Show that
`H ∪ K` is a subgroup exactly when `H ⊆ K` or `K ⊆ H`. -/
@[book "exr:cos-union"]
def CosUnion : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G), IsSubgroup ((H : Set G) ∪ K) ↔ H ≤ K ∨ K ≤ H

/-- Replace `sorry` by your proof. -/
theorem cosUnion : CosUnion := by
  sorry

/-- **Exercise (finite orders and closed sets).** Let `H` be a nonempty subset of a group `G`
that is closed under products, and suppose that every element of `H` has finite order. Show that
`H` is a subgroup. Find such a set in `ℤ` that is not a subgroup, and say which element of it has
infinite order.

In Lean: the set in `ℤ` is `{n : ℤ | 0 < n}`, and `1` has infinite order. -/
@[book "exr:cos-finite-order-test"]
def CosFiniteOrderTest : Prop :=
  (∀ (G : Type) [Group G] (H : Set G), H.Nonempty → (∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) →
      (∀ a ∈ H, IsOfFinOrder a) → IsSubgroup H) ∧
    (∀ a b : ℤ, 0 < a → 0 < b → 0 < a + b) ∧
    (¬∃ K : AddSubgroup ℤ, (K : Set ℤ) = {n : ℤ | 0 < n}) ∧ ¬IsOfFinAddOrder (1 : ℤ)

/-- Replace `sorry` by your proof. -/
theorem cosFiniteOrderTest : CosFiniteOrderTest := by
  sorry

/-- **Exercise (groups of even order).** Let `G` be a finite group of even order. Show that `G`
has an element of order 2. -/
@[book "exr:cos-even-order"]
def CosEvenOrder : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Even (Nat.card G) → ∃ g : G, orderOf g = 2

/-- Replace `sorry` by your proof. -/
theorem cosEvenOrder : CosEvenOrder := by
  sorry

/-- **Exercise (Wilson's theorem).** Let `p` be a prime. Show that `1` and `p - 1` are the only
elements of `U(p)` that are their own inverses. Then pair each other element of `U(p)` with its
inverse, and prove `(p - 1)! ≡ -1 (mod p)`. -/
@[book "exr:cos-wilson"]
def CosWilson : Prop :=
  ∀ p : ℕ, p.Prime → (∀ x : (ZMod p)ˣ, x⁻¹ = x ↔ x = 1 ∨ x = -1) ∧
    ((p - 1).factorial : ZMod p) = -1

/-- Replace `sorry` by your proof. -/
theorem cosWilson : CosWilson := by
  sorry

/-- **Exercise (finite subgroups of a field are cyclic).** Let `F` be a field and let `G` be a
finite subgroup of the multiplicative group `F^×`. Show that `G` is cyclic.

In Lean: the statement is the main claim.

Partial: The main task, that `G` is cyclic, is stated and proved. The steps of tasks 1 and 2 and the
generators of task 3 are not proved in Lean. -/
@[book "exr:cos-finite-field-cyclic"]
def CosFiniteFieldCyclic : Prop :=
  ∀ (F : Type) [Field F] (G : Subgroup Fˣ), Finite G → IsCyclic G

/-- Replace `sorry` by your proof. -/
theorem cosFiniteFieldCyclic : CosFiniteFieldCyclic := by
  sorry

end Math3.Exercises.A3
