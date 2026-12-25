/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A3.Ch09CompositionSeries

/-!
# A3 Groups, Chapter 9: exercises

The Lean form of some exercises of Chapter 9 of A3 Groups. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.A3.Ch09CompositionSeries`.
-/

namespace Math3.Exercises.A3

open Math3.A3

/-- **Exercise (series of a subgroup).** Let `H` be a subgroup of `G`, and let
`G = G_0 ⊇ ... ⊇ G_n = {e}` be a subnormal series of `G`. Show that `H ∩ G_{i+1}` is normal in
`H ∩ G_i` for each `i`.

Partial: This is task 1. Tasks 2 and 3 are not proved in Lean. -/
@[book "exr:jh-subgroup-series"]
def JhSubgroupSeries : Prop :=
  ∀ (G : Type) [Group G] (s : SubnormalSeries G) (H : Subgroup G) (i : ℕ),
    ((H ⊓ s.term (i + 1)).subgroupOf (H ⊓ s.term i)).Normal

/-- Replace `sorry` by your proof. -/
theorem jhSubgroupSeries : JhSubgroupSeries := by
  sorry

/-- **Exercise (normal subgroups of a p-group).** Let `G` be a group of order `p^n` with `p` prime,
and let `0 ≤ k ≤ n`. Show that `G` has a normal subgroup of order `p^k`.

Partial: This is task 1. Task 2 is not proved in Lean. -/
@[book "exr:jh-p-group-orders"]
def JhPGroupOrders : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p n : ℕ) [Fact p.Prime], Nat.card G = p ^ n →
    ∀ k ≤ n, ∃ H : Subgroup G, H.Normal ∧ Nat.card H = p ^ k

/-- Replace `sorry` by your proof. -/
theorem jhPGroupOrders : JhPGroupOrders := by
  sorry

/-- **Exercise (two maximal normal subgroups).** Let `M` and `N` be distinct maximal normal
subgroups of `G`. Show that `G/M ≅ N/(M ∩ N)`.

Partial: This is the first of two tasks. The second, `G/(M ∩ N) ≅ G/M × G/N`, is not proved in
Lean. -/
@[book "exr:jh-two-maximal"]
def JhTwoMaximal : Prop :=
  ∀ (G : Type) [Group G] (M N : Subgroup G) [M.Normal] [N.Normal], M ≠ N →
    IsMaximalNormal M → IsMaximalNormal N → Nonempty (G ⧸ M ≃* N ⧸ M.subgroupOf N)

/-- Replace `sorry` by your proof. -/
theorem jhTwoMaximal : JhTwoMaximal := by
  sorry

end Math3.Exercises.A3
