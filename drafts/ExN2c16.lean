/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Math3.Core

/-!
# N2 Multivariable Calculus, Chapter 16: exercises

The Lean form of the exercises of Chapter 16 of N2 Multivariable Calculus. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solutions are in `Math3.Solutions.N2.Ch16DifferentialForms`.
-/

namespace Math3.Exercises.N2

open scoped ContDiff

/-- **Exercise (d of d is zero in Lean).** For each 1-form `ω : E → E [⋀^Fin 1]→L[ℝ] ℝ` on a real
normed space `E` of class `C^∞`, `extDeriv (extDeriv ω) = 0`. Prove it with `extDeriv_extDeriv`.
-/
@[book "exr:df-lean"]
def DfLean : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (ω : E → E [⋀^Fin 1]→L[ℝ] ℝ),
    ContDiff ℝ ∞ ω → extDeriv (extDeriv ω) = 0

/-- Replace `sorry` by your proof. -/
theorem dfLean : DfLean := by
  sorry

end Math3.Exercises.N2
