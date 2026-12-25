/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A3.Ch10SolvableNilpotent

/-!
# A3 Groups, Chapter 10: exercises

The Lean form of some exercises of Chapter 10 of A3 Groups. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.A3.Ch10SolvableNilpotent`.
-/

namespace Math3.Exercises.A3

open Math3.A3

/-- **Exercise (class at most one).** Show that a nilpotent group has nilpotency class at most 1
exactly when it is abelian, and that it has class 0 exactly when it is trivial. -/
@[book "exr:solv-abelian-class"]
def SolvAbelianClass : Prop :=
  ∀ (G : Type) [Group G] [Group.IsNilpotent G],
    (Group.nilpotencyClass G ≤ 1 ↔ ∀ a b : G, a * b = b * a) ∧
      (Group.nilpotencyClass G = 0 ↔ Subsingleton G)

/-- Replace `sorry` by your proof. -/
theorem solvAbelianClass : SolvAbelianClass := by
  sorry

/-- **Exercise (maximal subgroups are normal).** Let `G` be a finite nilpotent group, and let `M` be
a maximal subgroup of `G`. Show that `M` is normal in `G`, and that `G/M` has prime order.

Partial: These are tasks 1 and 2. Task 3, the example in `S_3`, is not proved in Lean. -/
@[book "exr:solv-maximal-normal"]
def SolvMaximalNormal : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] (M : Subgroup G), IsCoatom M →
    M.Normal ∧ (Nat.card (G ⧸ M)).Prime

/-- Replace `sorry` by your proof. -/
theorem solvMaximalNormal : SolvMaximalNormal := by
  sorry

/-- **Exercise (subgroups of every order).** Let `G` be a finite nilpotent group, and let `d` divide
`|G|`. Show that `G` has a subgroup of order `d`.

Partial: This is the first task. The example `A_4`, which has no subgroup of order 6, is not proved
in Lean. -/
@[book "exr:solv-every-order"]
def SolvEveryOrder : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] (d : ℕ), d ∣ Nat.card G →
    ∃ H : Subgroup G, Nat.card H = d

/-- Replace `sorry` by your proof. -/
theorem solvEveryOrder : SolvEveryOrder := by
  sorry

end Math3.Exercises.A3
