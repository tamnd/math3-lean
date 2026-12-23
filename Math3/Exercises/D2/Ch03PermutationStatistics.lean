/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.D2.Ch03PermutationStatistics
import Math3.Core

/-!
# D2 Combinatorics, Chapter 3: exercises

The Lean form of the Lean exercises of Chapter 3 of D2 Combinatorics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solutions are in `Math3.Solutions.D2.Ch03PermutationStatistics`.
-/

namespace Math3.Exercises.D2

open Finset Equiv

/-- **Exercise (the sign at `q = -1`).** Deduce that for `n ≥ 2` there are as many even as odd
permutations of `[n]`, and as many permutations with even major index as with odd major index.

In Lean: the claim on the sign.

Partial: The first of the two claims, on even and odd permutations, is stated and proved. The
second, on the major index, is not proved in Lean. -/
@[book "exr:pst-sign-sum"]
def PstSignSum : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    #{w : Perm (Fin n) | Perm.sign w = 1} = #{w : Perm (Fin n) | Perm.sign w = -1}

/-- Replace `sorry` by your proof. -/
theorem pstSignSum : PstSignSum := by
  sorry

/-- **Exercise (inversions of the inverse).** Show that `inv (w⁻¹) = inv w` for each permutation
`w`, by a bijection between the inversions of `w` and those of `w⁻¹`.

In Lean: with `Math3.D2.invBook` for `inv`. The question on the plot of `w` is not stated. -/
@[book "exr:pst-inverse-inversions"]
def PstInverseInversions : Prop :=
  ∀ (n : ℕ) (w : Perm (Fin n)), Math3.D2.invBook w⁻¹ = Math3.D2.invBook w

/-- Replace `sorry` by your proof. -/
theorem pstInverseInversions : PstInverseInversions := by
  sorry

end Math3.Exercises.D2
