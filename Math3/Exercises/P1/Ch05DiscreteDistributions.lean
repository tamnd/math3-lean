/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Math3.Core

/-!
# P1 Chapter 5: exercises

The Lean form of the exercises of Chapter 5 of P1 Probability. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.P1.Ch05DiscreteDistributions`.
-/

namespace Math3.Exercises.P1

open Filter Topology

/-- **Exercise (the Poisson limit in Mathlib).** Mathlib states the Poisson limit for real
numbers `pₙ` with `n pₙ → r` as the theorem
`ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop`. It takes `k` as an explicit
argument. Complete the proof, and compare the statement with the Poisson limit theorem
`thm:poisson-limit`. Which hypothesis of the book is missing? -/
@[book "exr:dl-lean-poisson-limit"]
def DlLeanPoissonLimit : Prop :=
  ∀ (p : ℕ → ℝ) (r : ℝ) (k : ℕ), Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 r) →
    Tendsto (fun n : ℕ => (n.choose k : ℝ) * p n ^ k * (1 - p n) ^ (n - k)) atTop
      (𝓝 (Real.exp (-r) * r ^ k / k.factorial))

/-- Replace `sorry` by your proof. -/
theorem dlLeanPoissonLimit : DlLeanPoissonLimit := by
  sorry

end Math3.Exercises.P1
