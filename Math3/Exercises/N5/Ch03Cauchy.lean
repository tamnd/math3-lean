/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Math3.Core

/-!
# N5 Complex Analysis, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of N5 Complex Analysis. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N5.Ch03Cauchy`.
-/

namespace Math3.Exercises.N5

/-- **Exercise (circle integrals in Lean).** Mathlib writes the integral over `C(c, R)` as
`∮ z in C(c, R), f z`. Prove in Lean that `∮_{C(c, 1)} dz / (z - c) = 2πi` for each `c`, with
`circleIntegral.integral_sub_center_inv`, and that `∮_{C(c, R)} (z - c)^2 dz = 0` for each `c`
and each `R`, with `circleIntegral.integral_sub_zpow_of_ne` and the exponent as an integer. -/
@[book "exr:cint-lean"]
def CintLean : Prop :=
  (∀ c : ℂ, (∮ z in C(c, 1), (z - c)⁻¹) = 2 * Real.pi * Complex.I) ∧
    ∀ (c : ℂ) (R : ℝ), (∮ z in C(c, R), (z - c) ^ (2 : ℤ)) = 0

/-- Replace `sorry` by your proof. -/
theorem cintLean : CintLean := by
  sorry

end Math3.Exercises.N5
