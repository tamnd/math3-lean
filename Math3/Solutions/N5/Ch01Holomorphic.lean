/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Norm
import Math3.Exercises.N5.Ch01Holomorphic

/-!
# N5 Complex Analysis, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of N5 Complex Analysis, stated in
`Math3.Exercises.N5.Ch01Holomorphic`. The proof here is complete.
-/

namespace Math3.Solutions.N5

open Math3.Exercises.N5

/-- Solution of the exercise `exr:hol-lean`. The first two parts are `norm_mul` and
`norm_add_le`. The third part is `Complex.mul_conj` with `Complex.normSq_eq_norm_sq`. The
parallelogram law follows from `parallelogram_law_with_norm` for the real inner product space
`ℂ`. -/
@[book "exr:hol-lean"]
theorem holLean : HolLean := by
  intro z w
  refine ⟨norm_mul z w, norm_add_le z w, ?_, ?_⟩
  · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · have h := parallelogram_law_with_norm ℝ z w
    nlinarith [h]

end Math3.Solutions.N5
