/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Math3.Core

/-!
# N3 Real Analysis, Chapter 13: exercises

The Lean form of the Lean exercise of Chapter 13 of N3 Real Analysis. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.N3.Ch13Lebesgue`.
-/

namespace Math3.Exercises.N3

open Set MeasureTheory

/-- **Exercise (measure zero in Lean).** Mathlib writes `volume` for the length of the subsets of
`ℝ`, and a set of measure zero is a set `s` with `volume s = 0`. Prove in Lean that the set of the
rationals, as the range of the map `((↑) : ℚ → ℝ)`, has measure zero, and that the set of the
irrationals in `[0, 1]` has measure `1`. -/
@[book "exr:leb-lean"]
def LebLean : Prop :=
  volume (range ((↑) : ℚ → ℝ)) = 0 ∧ volume (Icc (0 : ℝ) 1 \ range ((↑) : ℚ → ℝ)) = 1

/-- Replace `sorry` by your proof. -/
theorem lebLean : LebLean := by
  sorry

end Math3.Exercises.N3
