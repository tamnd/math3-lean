/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Math3.Core

/-!
# N5 Complex Analysis, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of N5 Complex Analysis. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N5.Ch12GammaZeta`.
-/

namespace Math3.Exercises.N5

/-- **Exercise (the reflection formula in Lean).** Mathlib states the reflection formula as
`Complex.Gamma_mul_Gamma_one_sub`. Prove `Γ(1/2)² = π` from it, and prove
`Γ(1/4) Γ(3/4) = π √2` for the real gamma function from `Real.Gamma_mul_Gamma_one_sub`. -/
@[book "exr:gz-lean"]
def GzLean : Prop :=
  Complex.Gamma (1 / 2) ^ 2 = Real.pi ∧
    Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2

/-- Replace `sorry` by your proof. -/
theorem gzLean : GzLean := by
  sorry

end Math3.Exercises.N5
