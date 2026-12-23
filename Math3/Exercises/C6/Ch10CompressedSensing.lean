/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Math3.Core

/-!
# C6 Signal Processing, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of C6 Signal Processing. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C6.Ch10CompressedSensing`.
-/

namespace Math3.Exercises.C6

/-- **Exercise (a Vandermonde determinant in Lean).** Let `t 1, …, t 4` be distinct real numbers.
Prove in Lean that the `4 × 4` matrix with the entries `t i ^ j`, `0 ≤ j ≤ 3`, has a nonzero
determinant. What does this say about a matrix with the columns `(1, t i, t i^2, t i^3)` and
`2`-sparse vectors? -/
@[book "exr:cpsr-lean"]
def CpsrLean : Prop :=
  ∀ t : Fin 4 → ℝ, Function.Injective t →
    (Matrix.of fun i j : Fin 4 => t i ^ (j : ℕ)).det ≠ 0

/-- Replace `sorry` by your proof. -/
theorem cpsrLean : CpsrLean := by
  sorry

end Math3.Exercises.C6
