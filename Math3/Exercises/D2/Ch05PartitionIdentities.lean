/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.D2.Ch05PartitionIdentities
import Math3.Core

/-!
# D2 Combinatorics, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of D2 Combinatorics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.D2.Ch05PartitionIdentities`.
-/

namespace Math3.Exercises.D2

open Finset

/-- **Exercise (partitions with at most two parts).** Let `p_{≤k}(n)` be the number of partitions of
`n` into at most `k` parts. Prove `p_{≤2}(n) = ⌊n/2⌋ + 1`.

In Lean: part 1.

Partial: Task 1 is stated and proved. Tasks 2 and 3, on `p_{≤3}(n)` for `n ≤ 12`, are not proved in
Lean. -/
@[book "exr:ptid-at-most-k"]
def PtidAtMostTwo : Prop :=
  ∀ n : ℕ, #{p : n.Partition | Multiset.card p.parts ≤ 2} = n / 2 + 1

/-- Replace `sorry` by your proof. -/
theorem ptidAtMostTwo : PtidAtMostTwo := by
  sorry

end Math3.Exercises.D2
