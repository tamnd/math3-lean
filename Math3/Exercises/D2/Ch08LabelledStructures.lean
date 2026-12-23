/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.D2.Ch08LabelledStructures
import Math3.Core

/-!
# D2 Combinatorics, Chapter 8: exercises

The Lean form of the Lean exercises of Chapter 8 of D2 Combinatorics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solutions are in `Math3.Solutions.D2.Ch08LabelledStructures`.
-/

namespace Math3.Exercises.D2

open Finset
open scoped Nat

/-- **Exercise (small involutions).** List the 10 involutions of `[4]`, grouped by their number of
2-cycles. Compute `t_n` for `n ≤ 6` with the sum `t_n = ∑_j n!/(j! 2^j (n - 2j)!)`, and check the
recurrence `t_n = t_{n-1} + (n - 1) t_{n-2}`.

In Lean: the values `1, 1, 2, 4, 10, 26, 76` of the sum for `n ≤ 6`, and the recurrence for
`2 ≤ n ≤ 6`.

Partial: Task 2 is stated and proved. Task 1, the list of the involutions of `[4]`, is not given in
Lean. -/
@[book "exr:lbl-involutions-small"]
def LblInvolutionsSmall : Prop :=
  (List.range 7).map (fun n => ∑ j ∈ range (n / 2 + 1), n ! / (j ! * 2 ^ j * (n - 2 * j)!)) =
      [1, 1, 2, 4, 10, 26, 76] ∧
    ∀ n < 5, ∑ j ∈ range ((n + 2) / 2 + 1), (n + 2)! / (j ! * 2 ^ j * (n + 2 - 2 * j)!) =
      ∑ j ∈ range ((n + 1) / 2 + 1), (n + 1)! / (j ! * 2 ^ j * (n + 1 - 2 * j)!) +
        (n + 1) * ∑ j ∈ range (n / 2 + 1), n ! / (j ! * 2 ^ j * (n - 2 * j)!)

/-- Replace `sorry` by your proof. -/
theorem lblInvolutionsSmall : LblInvolutionsSmall := by
  sorry

/-- **Exercise (mappings with no fixed point).** Count the mappings of `[n]` with no fixed point
directly. Show that their series is `exp(-T(x))/(1 - T(x))`, and check its coefficients for `n ≤ 3`.

In Lean: part 1, the count `(n - 1)^n`.

Partial: Task 1 is stated and proved. Tasks 2 and 3, on the series, are not proved in Lean. -/
@[book "exr:lbl-no-fixed-maps"]
def LblNoFixedMaps : Prop :=
  ∀ n : ℕ, Fintype.card {f : Fin n → Fin n // ∀ i, f i ≠ i} = (n - 1) ^ n

/-- Replace `sorry` by your proof. -/
theorem lblNoFixedMaps : LblNoFixedMaps := by
  sorry

end Math3.Exercises.D2
