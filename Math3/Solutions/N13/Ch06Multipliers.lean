/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N13.Ch06Multipliers

/-!
# N13 Harmonic Analysis, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of N13 Harmonic Analysis, stated in
`Math3.Exercises.N13.Ch06Multipliers`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.N13

open Math3.Exercises.N13 SchwartzMap FourierTransform

/-- The operator of `g` after the operator of `h` has the symbol `g * h`. Between the two
products the transform and its inverse cancel, and `smulLeftCLM_smulLeftCLM_apply` joins the
products. This lemma needs the temperate growth. -/
theorem multiplier_comp {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {g h : E → ℂ}
    (hg : g.HasTemperateGrowth) (hh : h.HasTemperateGrowth) (f : 𝓢(E, ℂ)) :
    fourierMultiplierCLM ℂ g (fourierMultiplierCLM ℂ h f) = fourierMultiplierCLM ℂ (g * h) f := by
  simp only [fourierMultiplierCLM_apply, fourier_fourierInv_eq]
  rw [smulLeftCLM_smulLeftCLM_apply hg hh]

/-- Solution of the exercise `exr:hml-lean`.
`fourierMultiplierCLM_apply` writes the operator as the transform, the product with the symbol
and the inverse transform; see `multiplier_comp`. The two operators commute, since `g * h` is
`h * g`. -/
@[book "exr:hml-lean"]
theorem hmlLean : HmlLean.{u} := by
  delta HmlLean
  intro E _ _ _ _ _ g h hg hh f
  exact ⟨multiplier_comp hg hh f, by rw [multiplier_comp hg hh, multiplier_comp hh hg, mul_comm]⟩

end Math3.Solutions.N13
