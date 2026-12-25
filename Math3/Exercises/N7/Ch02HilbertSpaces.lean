/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Math3.Core

/-!
# N7 Functional Analysis, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of N7 Functional Analysis. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N7.Ch02HilbertSpaces`.
-/

namespace Math3.Exercises.N7

/-- **Exercise (the parallelogram law in Lean).** In Lean with Mathlib, let `E` be a real inner
product space. Prove the parallelogram law for `x y : E`. -/
@[book "exr:hilb-lean"]
def HilbLean : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E),
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)

/-- Replace `sorry` by your proof. -/
theorem hilbLean : HilbLean := by
  sorry

end Math3.Exercises.N7
