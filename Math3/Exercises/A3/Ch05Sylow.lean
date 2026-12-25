/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A3.Ch05Sylow

/-!
# A3 Groups, Chapter 5: exercises

The Lean form of some exercises of Chapter 5 of A3 Groups. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.A3.Ch05Sylow`.
-/

namespace Math3.Exercises.A3

open Math3.A3

/-- **Exercise (groups of order 45).** Let `G` be a group of order 45. Show that
`n_3 = n_5 = 1`, so that both Sylow subgroups are normal. -/
@[book "exr:syl-order-45"]
def SylOrder45 : Prop :=
  ∀ (G : Type) [Group G], Nat.card G = 45 → sylowNumber 3 G = 1 ∧ sylowNumber 5 G = 1

/-- Replace `sorry` by your proof. -/
theorem sylOrder45 : SylOrder45 := by
  sorry

/-- **Exercise (groups of order pq).** Show that every group of order 15, 33 or 35 is cyclic.

In Lean: the statement is part 1.

Partial: Task 1 is stated and proved. Tasks 2 and 3, on the order 21 and the primes `q`, are not
proved in Lean. -/
@[book "exr:syl-pq-examples"]
def SylPqExamples : Prop :=
  ∀ (G : Type) [Group G], Nat.card G = 15 ∨ Nat.card G = 33 ∨ Nat.card G = 35 → IsCyclic G

/-- Replace `sorry` by your proof. -/
theorem sylPqExamples : SylPqExamples := by
  sorry

/-- **Exercise (subgroups that contain a normalizer).** Let `P` be a Sylow `p`-subgroup of a finite
group `G`, and let `H` be a subgroup with `N_G(P) ⊆ H`. Show that `N_G(H) = H`.

In Lean: the statement is the first part; the special case `H = N_G(P)` is
`Math3.A3.normalizer_normalizer_sylow`. -/
@[book "exr:syl-normalizer-overgroup"]
def SylNormalizerOvergroup : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G) (H : Subgroup G),
    Subgroup.normalizer ((P : Subgroup G) : Set G) ≤ H → Subgroup.normalizer (H : Set G) = H

/-- Replace `sorry` by your proof. -/
theorem sylNormalizerOvergroup : SylNormalizerOvergroup := by
  sorry

/-- **Exercise (a `p`-subgroup in the normalizer).** Let `P` be a Sylow `p`-subgroup of `G` and
`Q` a `p`-subgroup with `Q ⊆ N_G(P)`. Show that `Q ⊆ P`.

In Lean: the statement is part 2.

Partial: Task 2 is stated and proved. Task 1, on the product `QP`, and task 3, the second proof of
`n_p ≡ 1 (mod p)`, are not proved in Lean. -/
@[book "exr:syl-p-subgroup-normalizer"]
def SylPSubgroupNormalizer : Prop :=
  ∀ (G : Type) [Group G] (p : ℕ) (P : Sylow p G) (Q : Subgroup G), IsPGroup p Q →
    Q ≤ Subgroup.normalizer ((P : Subgroup G) : Set G) → Q ≤ P

/-- Replace `sorry` by your proof. -/
theorem sylPSubgroupNormalizer : SylPSubgroupNormalizer := by
  sorry

end Math3.Exercises.A3
