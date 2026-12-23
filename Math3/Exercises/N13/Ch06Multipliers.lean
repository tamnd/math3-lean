/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Distribution.FourierMultiplier
import Math3.Core

/-!
# N13 Harmonic Analysis, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of N13 Harmonic Analysis. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.N13.Ch06Multipliers`.
-/

universe u

namespace Math3.Exercises.N13

open SchwartzMap

/-- **Exercise (the product of two multipliers in Lean).** Mathlib has the operator $T_g$ on
Schwartz functions as `SchwartzMap.fourierMultiplierCLM`. Prove in Lean that $T_g T_h = T_{gh}$
for two symbols of temperate growth, and that $T_g$ and $T_h$ commute. -/
@[book "exr:hml-lean"]
def HmlLean : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (g h : E → ℂ), g.HasTemperateGrowth →
    h.HasTemperateGrowth → ∀ f : 𝓢(E, ℂ),
      fourierMultiplierCLM ℂ g (fourierMultiplierCLM ℂ h f) = fourierMultiplierCLM ℂ (g * h) f ∧
        fourierMultiplierCLM ℂ g (fourierMultiplierCLM ℂ h f) =
          fourierMultiplierCLM ℂ h (fourierMultiplierCLM ℂ g f)

/-- Replace `sorry` by your proof. -/
theorem hmlLean : HmlLean.{u} := by
  sorry

end Math3.Exercises.N13
