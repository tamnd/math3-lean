/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Math3.Core

/-!
# N13 Harmonic Analysis, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of N13 Harmonic Analysis. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.N13.Ch01MaximalFunction`.
-/

namespace Math3.Exercises.N13

/-- **Exercise (dyadic intervals in Lean).** State and prove in Lean that two dyadic intervals
$[k 2^{-i}, (k+1) 2^{-i})$ and $[l 2^{-j}, (l+1) 2^{-j})$ with integers $i, j, k, l$ are nested
or disjoint. -/
@[book "exr:hmx-lean"]
def HmxLean : Prop :=
  ∀ i j k l : ℤ,
    Set.Ico ((k : ℝ) * 2 ^ (-i)) ((k + 1) * 2 ^ (-i)) ⊆
        Set.Ico ((l : ℝ) * 2 ^ (-j)) ((l + 1) * 2 ^ (-j)) ∨
      Set.Ico ((l : ℝ) * 2 ^ (-j)) ((l + 1) * 2 ^ (-j)) ⊆
        Set.Ico ((k : ℝ) * 2 ^ (-i)) ((k + 1) * 2 ^ (-i)) ∨
      Disjoint (Set.Ico ((k : ℝ) * 2 ^ (-i)) ((k + 1) * 2 ^ (-i)))
        (Set.Ico ((l : ℝ) * 2 ^ (-j)) ((l + 1) * 2 ^ (-j)))

/-- Replace `sorry` by your proof. -/
theorem hmxLean : HmxLean := by
  sorry

end Math3.Exercises.N13
