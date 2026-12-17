/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.List.Sort
import Math3.Core

/-!
# D1 Discrete Mathematics, Chapter 16: exercises

The Lean form of the exercises of Chapter 16 of D1 Discrete Mathematics. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.D1.Ch16Asymptotics`.
-/

namespace Math3.Exercises.D1

/-- **Exercise (merge sort in Lean).** Lean's library defines merge sort on lists as
`List.mergeSort`, which takes a list and a comparison function `le : α → α → Bool`. Prove that
merge sort on natural numbers sorts a list and keeps its elements. Use `List.sortedLE_mergeSort`
and `List.mergeSort_perm`. Then evaluate
`#eval [5, 2, 4, 6, 1, 3].mergeSort (fun x y => decide (x ≤ y))`. Which part of the theorem that
merge sort is correct does each of the two library facts state?

In Lean: the `#eval` and the question are not part of the statement. The first fact states that
the output is sorted, and the second that it has the same elements as the input. -/
@[book "exr:asy-lean"]
def AsyLean : Prop :=
  ∀ l : List ℕ, (l.mergeSort fun x y => decide (x ≤ y)).SortedLE ∧
    (l.mergeSort fun x y => decide (x ≤ y)).Perm l

/-- Replace `sorry` by your proof. -/
theorem asyLean : AsyLean := by
  sorry

end Math3.Exercises.D1
