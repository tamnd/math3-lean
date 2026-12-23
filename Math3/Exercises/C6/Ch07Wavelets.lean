/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# C6 Signal Processing, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of C6 Signal Processing. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C6.Ch07Wavelets`.
-/

namespace Math3.Exercises.C6

/-- **Exercise (one Haar step keeps the energy, in Lean).** State and prove in Lean 4 with Mathlib
that `((a + b) / √2)^2 + ((a - b) / √2)^2 = a^2 + b^2` for real `a`, `b`. The lemmas `div_pow`
and `Real.sq_sqrt` and the tactic `ring` are enough. -/
@[book "exr:wvlt-lean"]
def WvltLean : Prop :=
  ∀ a b : ℝ, ((a + b) / √2) ^ 2 + ((a - b) / √2) ^ 2 = a ^ 2 + b ^ 2

/-- Replace `sorry` by your proof. -/
theorem wvltLean : WvltLean := by
  sorry

end Math3.Exercises.C6
