/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Math3.Core

/-!
# N5 Complex Analysis, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of N5 Complex Analysis. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N5.Ch07ArgumentPrinciple`.
-/

namespace Math3.Exercises.N5

/-- **Exercise (the open mapping theorem in Lean).** Prove that a nonconstant entire function
`f : ℂ → ℂ` has an open range. Use `AnalyticOnNhd.is_constant_or_isOpen` on `Set.univ`. -/
@[book "exr:argp-lean"]
def ArgpLean : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (¬∃ w, ∀ z, f z = w) → IsOpen (Set.range f)

/-- Replace `sorry` by your proof. -/
theorem argpLean : ArgpLean := by
  sorry

end Math3.Exercises.N5
