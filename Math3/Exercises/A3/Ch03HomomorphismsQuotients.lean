/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A3.Ch03HomomorphismsQuotients

/-!
# A3 Groups, Chapter 3: exercises

The Lean form of some exercises of Chapter 3 of A3 Groups. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.A3.Ch03HomomorphismsQuotients`.
-/

namespace Math3.Exercises.A3

open Math3.A3
open scoped Pointwise

/-- **Exercise (a cyclic quotient by the center).** Let `G` be a group with `G/Z(G)` cyclic. Show
that `G` is abelian. Conclude that a group `G` of order 8 with `|Z(G)| = 4` does not exist. -/
@[book "exr:hom-center-cyclic-quotient"]
def HomCenterCyclicQuotient : Prop :=
  (∀ (G : Type) [Group G], IsCyclic (G ⧸ Subgroup.center G) → IsAbelian G) ∧
    ∀ (G : Type) [Group G], Nat.card G = 8 → Nat.card (Subgroup.center G) ≠ 4

/-- Replace `sorry` by your proof. -/
theorem homCenterCyclicQuotient : HomCenterCyclicQuotient := by
  sorry

/-- **Exercise (inner automorphisms).** Show that `Inn(G) ≅ G/Z(G)`. Find `Inn(D₄)` and
`Inn(S₃)`.

In Lean: `Inn(G)` is the image of conjugation `MulAut.conj : G →* MulAut G`. The statement is the
isomorphism.

Partial: The first task, the isomorphism, is stated and proved. The groups `Inn(D₄)` and `Inn(S₃)`
are not found in Lean. -/
@[book "exr:hom-inner-center"]
def HomInnerCenter : Prop :=
  ∀ (G : Type) [Group G],
    Nonempty (G ⧸ Subgroup.center G ≃* (MulAut.conj : G →* MulAut G).range)

/-- Replace `sorry` by your proof. -/
theorem homInnerCenter : HomInnerCenter := by
  sorry

/-- **Exercise (the second isomorphism theorem).** Prove the second isomorphism theorem: for a
subgroup `H` and a normal subgroup `N` of `G`, the set `HN` is the subgroup `H ⊔ N`, and
`HN/N ≅ H/(H ∩ N)`. -/
@[book "exr:hom-second-proof"]
def HomSecondProof : Prop :=
  ∀ (G : Type) [Group G] (H N : Subgroup G) [N.Normal],
    ((H ⊔ N : Subgroup G) : Set G) = (H : Set G) * N ∧
      Nonempty ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N) ≃* H ⧸ N.subgroupOf H)

/-- Replace `sorry` by your proof. -/
theorem homSecondProof : HomSecondProof := by
  sorry

/-- **Exercise (automorphisms of a cyclic group).** Prove that `k ↦ μ_k`, with `μ_k(x) = kx`, is
an isomorphism from `U(n)` to `Aut(ℤ/n)`.

In Lean: `Aut(ℤ/n)` is `MulAut (Multiplicative (ZMod n))`. -/
@[book "exr:hom-aut-cyclic-proof"]
def HomAutCyclicProof : Prop :=
  ∀ n : ℕ, ∃ e : UnitsMod n ≃* MulAut (Multiplicative (ZMod n)),
    ∀ (k : UnitsMod n) (x : ZMod n),
      e k (Multiplicative.ofAdd x) = Multiplicative.ofAdd ((k : ZMod n) * x)

/-- Replace `sorry` by your proof. -/
theorem homAutCyclicProof : HomAutCyclicProof := by
  sorry

end Math3.Exercises.A3
