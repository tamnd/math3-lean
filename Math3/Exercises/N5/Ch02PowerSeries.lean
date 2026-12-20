/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Math3.Core

/-!
# N5 Complex Analysis, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of N5 Complex Analysis. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N5.Ch02PowerSeries`.
-/

namespace Math3.Exercises.N5

/-- **Exercise (power series in Lean).** Prove in Lean that `e^{z + 2πin} = e^z` for each integer
`n`, from `Complex.exp_periodic` and `Function.Periodic.int_mul`; that `e^z = 1` exactly when
`z = 2πin` for an integer `n`, with `Complex.exp_eq_one_iff`; and that `log (e^z) = z` on the
strip `-π < Im z ≤ π`, with `Complex.log_exp`. -/
@[book "exr:cps-lean"]
def CpsLean : Prop :=
  (∀ (z : ℂ) (n : ℤ), Complex.exp (z + n * (2 * Real.pi * Complex.I)) = Complex.exp z) ∧
    (∀ z : ℂ, Complex.exp z = 1 ↔ ∃ n : ℤ, z = n * (2 * Real.pi * Complex.I)) ∧
    ∀ z : ℂ, -Real.pi < z.im → z.im ≤ Real.pi → Complex.log (Complex.exp z) = z

/-- Replace `sorry` by your proof. -/
theorem cpsLean : CpsLean := by
  sorry

end Math3.Exercises.N5
