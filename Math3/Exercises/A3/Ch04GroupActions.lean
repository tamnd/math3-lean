/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A3.Ch04GroupActions

/-!
# A3 Groups, Chapter 4: exercises

The Lean form of some exercises of Chapter 4 of A3 Groups. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.A3.Ch04GroupActions`.
-/

namespace Math3.Exercises.A3

open Math3.A3
open scoped Pointwise

/-- **Exercise (groups of order p cubed).** Let `G` be a group of order `p³`, with `p` prime, that
is not abelian. Show that `|Z(G)| = p`.

In Lean: the statement is part 1.

Partial: Task 1 is stated and proved. Tasks 2 and 3, on `G/Z(G)` and on the examples, are not proved
in Lean. -/
@[book "exr:act-order-p-cubed"]
def ActOrderPCubed : Prop :=
  ∀ (p : ℕ) (G : Type) [Group G], p.Prime → Nat.card G = p ^ 3 → ¬IsAbelian G →
    Nat.card (Subgroup.center G) = p

/-- Replace `sorry` by your proof. -/
theorem actOrderPCubed : ActOrderPCubed := by
  sorry

/-- **Exercise (index the smallest prime).** Prove that a subgroup of index `p` is normal, where
`p` is the smallest prime that divides `|G|`.

In Lean: the statement is the corollary; the steps of the book are not stated. -/
@[book "exr:act-smallest-prime-proof"]
def ActSmallestPrimeProof : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (p : ℕ), p.Prime → p ∣ Nat.card G →
    (∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q) → H.index = p → H.Normal

/-- Replace `sorry` by your proof. -/
theorem actSmallestPrimeProof : ActSmallestPrimeProof := by
  sorry

/-- **Exercise (stabilizers and fixed points of conjugates).** Let `G` act on `X`. Show that
`G_{g • x} = g G_x g⁻¹`, and that `X^{hgh⁻¹} = h • X^g`.

In Lean: the statement is parts 1 and 2.

Partial: Tasks 1 and 2 are stated and proved. Task 3, on the kernel of a transitive action, is not
proved in Lean. -/
@[book "exr:act-stabilizer-conjugate"]
def ActStabilizerConjugate : Prop :=
  ∀ (G X : Type) [Group G] [MulAction G X] (x : X) (g h : G),
    MulAction.stabilizer G (g • x) = (MulAction.stabilizer G x).map (MulAut.conj g).toMonoidHom ∧
      MulAction.fixedBy X (h * g * h⁻¹) = h • MulAction.fixedBy X g

/-- Replace `sorry` by your proof. -/
theorem actStabilizerConjugate : ActStabilizerConjugate := by
  sorry

/-- **Exercise (the probability that two elements commute).** Let `k` be the number of conjugacy
classes of a finite group `G`. Show that the number of pairs `(x, y)` with `xy = yx` is `k |G|`.

In Lean: the statement is part 1, for every group, with `Nat.card` equal to 0 for an infinite set.

Partial: Task 1 is stated and proved. Tasks 2 to 4, with the bound `5/8` and the examples, are not
proved in Lean. -/
@[book "exr:act-commuting-probability"]
def ActCommutingProbability : Prop :=
  ∀ (G : Type) [Group G],
    Nat.card {q : G × G // q.1 * q.2 = q.2 * q.1} = Nat.card (ConjClasses G) * Nat.card G

/-- Replace `sorry` by your proof. -/
theorem actCommutingProbability : ActCommutingProbability := by
  sorry

end Math3.Exercises.A3
