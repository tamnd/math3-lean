/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.CentralLimitTheorem
import Math3.Core

/-!
# P1 Probability, Chapter 11: exercises

The Lean form of the exercises of Chapter 11 of P1 Probability. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.P1.Ch11CentralLimitTheorem`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

universe u

namespace Math3.Exercises.P1

/-- **Exercise (the central limit theorem in Lean).** In Mathlib,
`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub` is the central limit theorem for
real i.i.d. variables with a finite second moment. Its limit is a variable `Y` with the normal
law of the mean 0 and the variance `σ²`, on a second probability space. Complete the proof. Then
explain why the statement divides by `√n` and not by `σ √n`, and how the proposition on affine
maps connects it with the central limit theorem. -/
@[book "exr:clt-lean"]
def CltLean : Prop :=
  ∀ (Ω Ω' : Type u) [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
    [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P'] (X : ℕ → Ω → ℝ)
    (Y : Ω' → ℝ), HasLaw Y (gaussianReal 0 Var[X 0; P].toNNReal) P' → MemLp (X 0) 2 P →
    iIndepFun X P → (∀ i, IdentDistrib (X i) (X 0) P P) →
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * P[X 0]))
      atTop Y (fun _ ↦ P) P'

/-- Replace `sorry` by your proof. -/
theorem cltLean : CltLean.{u} := by
  sorry

end Math3.Exercises.P1
