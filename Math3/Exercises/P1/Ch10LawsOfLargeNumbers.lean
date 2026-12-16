/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.StrongLaw
import Math3.Core

/-!
# P1 Probability, Chapter 10: exercises

The Lean form of the exercises of Chapter 10 of P1 Probability. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.P1.Ch10LawsOfLargeNumbers`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset

universe u

namespace Math3.Exercises.P1

/-- **Exercise (the strong law in Lean).** In Mathlib, `ProbabilityTheory.strong_law_ae_real` is
the strong law for real variables. Its conditions are: `X 0` is integrable, the `X i` are pairwise
independent, and each `X i` has the law of `X 0` (`ProbabilityTheory.IdentDistrib`). Complete the
proof. -/
@[book "exr:lln-lean-strong-law"]
def LlnLeanStrongLaw : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
    Integrable (X 0) P → Pairwise (fun i j => IndepFun (X i) (X j) P) →
    (∀ i, IdentDistrib (X i) (X 0) P P) →
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ range n, X i ω) / n) atTop (𝓝 P[X 0])

/-- Replace `sorry` by your proof. -/
theorem llnLeanStrongLaw : LlnLeanStrongLaw.{u} := by
  sorry

end Math3.Exercises.P1
