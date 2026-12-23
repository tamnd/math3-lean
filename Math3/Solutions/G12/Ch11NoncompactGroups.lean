/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Math3.Exercises.G12.Ch11NoncompactGroups

/-!
# G12 Lie Groups, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of G12 Lie Groups, stated in
`Math3.Exercises.G12.Ch11NoncompactGroups`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.G12

open Math3.Exercises.G12

open Matrix

/-- Solution of the exercise `exr:ncss-lean`.
If `c = g₂₁ ≠ 0`, we can take `b = !![1, g₁₁/c; 0, 1]` and `b' = !![c, g₂₂; 0, 1/c]`. The
product `bwb'` is `g` because `g₁₁g₂₂ - 1 = g₁₂c`. -/
@[book "exr:ncss-lean"]
theorem ncssLean : NcssLean.{u} := by
  delta NcssLean
  intro F _ g hg
  by_cases hc : g 1 0 = 0
  · exact Or.inl hc
  · right
    have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← det_fin_two, hg]
    refine ⟨!![1, g 0 0 / g 1 0; 0, 1], !![g 1 0, g 1 1; 0, 1 / g 1 0], ?_, ?_, rfl, rfl, ?_⟩
    · simp [det_fin_two]
    · simp [det_fin_two, hc]
    · ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hc]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        field_simp
        linear_combination -h
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]

end Math3.Solutions.G12
