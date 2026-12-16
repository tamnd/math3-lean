/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Math3.Core

/-!
# P1 Probability, Chapter 9: exercises

The Lean form of the exercises of Chapter 9 of P1 Probability. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.P1.Ch09GeneratingFunctions`.
-/

open MeasureTheory ProbabilityTheory

universe u

namespace Math3.Exercises.P1

/-- **Exercise (the normal mgf in Lean).** In Mathlib, `ProbabilityTheory.mgf X P t` is the mgf
`E[e^{tX}]` under the measure `P`, and `HasLaw X (gaussianReal μ v) P` says that `X` has the law
`N(μ, v)`. State the proposition on the mgf of the normal law in Lean, and prove it with the
theorem `ProbabilityTheory.mgf_gaussianReal`. In what type is the variance `v`?

Here is the statement: for every real `t`, `M_X(t) = exp(μt + vt²/2)`. The variance `v` is in
`NNReal`, the type of the real numbers `≥ 0`. -/
@[book "exr:gf-lean-mgf-normal"]
def GfLeanMgfNormal : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (μ : ℝ) (v : NNReal),
    HasLaw X (gaussianReal μ v) P → ∀ t : ℝ, mgf X P t = Real.exp (μ * t + v * t ^ 2 / 2)

/-- Replace `sorry` by your proof. -/
theorem gfLeanMgfNormal : GfLeanMgfNormal.{u} := by
  sorry

end Math3.Exercises.P1
