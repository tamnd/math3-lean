/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Math3.Core

/-!
# C8 Classical Mechanics, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of C8 Classical Mechanics. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C8.Ch09HamiltonJacobi`.
-/

namespace Math3.Exercises.C8

/-- **Exercise (the derivative of an integral in Lean).** Prove in Lean that `S(x) = ∫₀ˣ f(s) ds`
has the derivative `f(x)` if `f` is continuous. -/
@[book "exr:hjac-lean"]
def HjacLean : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → ∀ x : ℝ,
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, f s) (f x) x

/-- Replace `sorry` by your proof. -/
theorem hjacLean : HjacLean := by
  sorry

end Math3.Exercises.C8
