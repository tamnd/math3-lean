/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Math3.Exercises.N3.Ch13Lebesgue

/-!
# N3 Real Analysis, Chapter 13: solutions

The solution of the Lean exercise of Chapter 13 of N3 Real Analysis, stated in
`Math3.Exercises.N3.Ch13Lebesgue`. The proof here is complete.
-/

namespace Math3.Solutions.N3

open Set MeasureTheory Math3.Exercises.N3

/-- Solution of the exercise `exr:leb-lean`. The range of a map on `ℚ` is countable
(`Set.countable_range`), so it has measure zero (`Set.Countable.measure_zero`). Removing a set of
measure zero does not change the measure (`MeasureTheory.measure_sdiff_null`), and
`Real.volume_Icc` gives the length of `[0, 1]`. -/
@[book "exr:leb-lean"]
theorem lebLean : LebLean := by
  have h : volume (range ((↑) : ℚ → ℝ)) = 0 := (countable_range _).measure_zero volume
  refine ⟨h, ?_⟩
  rw [measure_sdiff_null h, Real.volume_Icc]
  simp

end Math3.Solutions.N3
