/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N7.Ch11BanachAlgebras

/-!
# N7 Functional Analysis, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of N7 Functional Analysis, stated in
`Math3.Exercises.N7.Ch11BanachAlgebras`. The proof here is complete.
-/

namespace Math3.Solutions.N7

open Math3.Exercises.N7

/-- Solution of the exercise `exr:gelf-lean`.
Mathlib takes the spectral radius in `ℝ≥0∞`, so the norms are cast there. The second statement
follows from `z ^ (n + 1) ∈ spectrum ℂ (a ^ (n + 1))` for `z ∈ spectrum ℂ a`, and `NormOneClass A`
is the condition `‖1‖ = 1` of `def:gelf-banach-algebra`. -/
@[book "exr:gelf-lean"]
theorem gelfLean : GelfLean := by
  delta GelfLean
  intro A _ _ _ a
  refine ⟨spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius a, ?_⟩
  intro _ n
  simpa using spectrum.spectralRadius_le_pow_nnNorm_pow_one_div ℂ a n

end Math3.Solutions.N7
