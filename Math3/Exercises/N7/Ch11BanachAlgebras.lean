/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Math3.Core

/-!
# N7 Functional Analysis, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of N7 Functional Analysis. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N7.Ch11BanachAlgebras`.
-/

namespace Math3.Exercises.N7

open Filter Topology ENNReal

/-- **Exercise (Gelfand's formula in Lean).** In Lean with Mathlib, let `A` be a complex Banach
algebra and `a : A`. Prove Gelfand's formula of `prop:gelf-radius` in the form that `(‖a ^ n‖₊ :
ℝ≥0∞) ^ (1 / n : ℝ)` tends to `spectralRadius ℂ a`. Use
`spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius`. Then prove that `spectralRadius ℂ a`
is at most `‖a ^ (n + 1)‖₊ ^ (1 / (n + 1))` when `‖1‖ = 1`. -/
@[book "exr:gelf-lean"]
def GelfLean : Prop :=
  ∀ {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (a : A),
    Tendsto (fun n : ℕ => (‖a ^ n‖₊ : ℝ≥0∞) ^ (1 / n : ℝ)) atTop (𝓝 (spectralRadius ℂ a)) ∧
      ∀ [NormOneClass A] (n : ℕ),
        spectralRadius ℂ a ≤ (‖a ^ (n + 1)‖₊ : ℝ≥0∞) ^ (1 / (n + 1) : ℝ)

/-- Replace `sorry` by your proof. -/
theorem gelfLean : GelfLean := by
  sorry

end Math3.Exercises.N7
