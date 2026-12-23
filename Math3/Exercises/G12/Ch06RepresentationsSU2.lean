/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Math3.Core

/-!
# G12 Lie Groups, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of G12 Lie Groups. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G12.Ch06RepresentationsSU2`.
-/

namespace Math3.Exercises.G12

open Real

/-- **Exercise (the product of two characters of `SU(2)` in Lean).** For `sin t ≠ 0` the values
of the characters satisfy `χ₁χₘ = χₘ₊₁ + χₘ₋₁`. Prove this in Lean as an identity of sines. For
`m = 0` the last term is `0`. -/
@[book "exr:sutw-lean"]
def SutwLean : Prop :=
  ∀ (m : ℕ) (t : ℝ), sin t ≠ 0 →
    sin (2 * t) / sin t * (sin ((m + 1) * t) / sin t) =
      sin ((m + 2) * t) / sin t + sin (m * t) / sin t

/-- Replace `sorry` by your proof. -/
theorem sutwLean : SutwLean := by
  sorry

end Math3.Exercises.G12
