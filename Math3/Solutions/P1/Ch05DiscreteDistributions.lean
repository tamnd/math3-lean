/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Math3.Exercises.P1.Ch05DiscreteDistributions

/-!
# P1 Chapter 5: solutions

The solutions of the Lean exercises of Chapter 5 of P1 Probability. Each proof here is complete.
-/

namespace Math3.Solutions.P1

/-- Solution of the exercise `exr:dl-lean-poisson-limit`. The theorem of Mathlib applies with
the explicit argument `k`. Compared with the book, the hypotheses `λ > 0` and `0 ≤ pₙ ≤ 1` are
missing: the limit of the numbers holds without them, and they are needed only to read the
numbers as the probabilities of `Bin(n, pₙ)` and of `Poisson(λ)`. -/
@[book "exr:dl-lean-poisson-limit"]
theorem dlLeanPoissonLimit : Math3.Exercises.P1.DlLeanPoissonLimit :=
  fun _ _ k hr => ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop k hr

end Math3.Solutions.P1
