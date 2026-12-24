/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Math3.Core

/-!
# G4 Manifolds, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of G4 Manifolds. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G4.Ch09IntegrationStokes`.
-/

namespace Math3.Exercises.G4

/-- **Exercise (Stokes in dimension `1` in Lean).** In dimension `1`, Stokes's theorem is the
fundamental theorem of calculus. In Mathlib it is `intervalIntegral.integral_eq_sub_of_hasDerivAt`.
Prove with it that `∫ x in a..b, f' x = f b - f a` when `f` has the derivative `f' x` at each
point of `[a, b]` and `f'` is integrable on the interval. -/
@[book "exr:stk-lean"]
def StkLean : Prop :=
  ∀ (f f' : ℝ → ℝ) (a b : ℝ), (∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x) →
    IntervalIntegrable f' MeasureTheory.volume a b → ∫ x in a..b, f' x = f b - f a

/-- Replace `sorry` by your proof. -/
theorem stkLean : StkLean := by
  sorry

end Math3.Exercises.G4
