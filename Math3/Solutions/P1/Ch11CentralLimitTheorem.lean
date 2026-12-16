/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.P1.Ch11CentralLimitTheorem

/-!
# P1 Probability, Chapter 11: solutions

The solutions of the Lean exercises of Chapter 11 of P1 Probability. Each proof here is complete.
-/

open MeasureTheory ProbabilityTheory Filter Topology

universe u

namespace Math3.Solutions.P1

/-- Solution of the exercise `exr:clt-lean`. The conditions of the exercise are those of the
Mathlib theorem, so the proof is one line. The limit `Y` has the variance `σ²`, not `1`, so there
is no division by `σ`. The standardized sum of the central limit theorem is `1/σ` times the
sequence of the statement; by the proposition on affine maps with `aₙ = 1/σ` and `bₙ = 0`, it
converges in distribution to `Y / σ`, which is standard normal. The condition `MemLp (X 0) 2 P`
says that `E[X₀²] < ∞`, the finite variance. -/
@[book "exr:clt-lean"]
theorem cltLean : Math3.Exercises.P1.CltLean.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ hY hX hindep hident =>
    tendstoInDistribution_inv_sqrt_mul_sum_sub hY hX hindep hident

end Math3.Solutions.P1
