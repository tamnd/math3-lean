/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Math3.Core

/-!
# N4 Ordinary Differential Equations, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of N4 Ordinary Differential Equations. The exercise
is a `def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry`
for you to fill in. The solution is in `Math3.Solutions.N4.Ch07BoundaryValue`.
-/

namespace Math3.Exercises.N4

/-- **Exercise (boundary value problems in Lean).** At `t = 1/2` the tent `G₀(1/2, s)` is `s/2`
for `s ≤ 1/2` and `(1 - s)/2` for `s ≥ 1/2`, and the solution of `-y'' = 1` with zero end values
has `y(1/2) = 1/8`. Prove in Lean that `∫₀^{1/2} s/2 ds + ∫_{1/2}^1 (1 - s)/2 ds = 1/8`, with the
integrals written as `intervalIntegral`. -/
@[book "exr:bvp-lean"]
def BvpLean : Prop :=
  (∫ s in (0 : ℝ)..(1 / 2), s / 2) + (∫ s in (1 / 2 : ℝ)..1, (1 - s) / 2) = 1 / 8

/-- Replace `sorry` by your proof. -/
theorem bvpLean : BvpLean := by
  sorry

end Math3.Exercises.N4
